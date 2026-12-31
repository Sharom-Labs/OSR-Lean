module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Rational terminals after conic substitution -/
namespace OSR.RubiExtension.Toolkit

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

/-- Polynomial monomials of a partial fraction expansion. -/
theorem rational_monomial (n : ℕ) (x : K) :
    HasDerivAt (fun t : K => t^(n+1) / (n+1)) (x^n) x := by
  have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  convert ((hasDerivAt_id x).fun_pow (n+1)).div_const ((n : K) + 1) using 1 <;> try rfl
  change _ = (↑(n+1) : K) * x^(n+1-1) * 1 / ((n : K)+1)
  simp only [show n+1-1=n by omega, Nat.cast_add, Nat.cast_one, mul_one]
  field_simp [hn]
  <;> ring

/-- Poles of order at least two, indexed by their positive predecessor. -/
theorem rational_higher_pole {x z : K} (hx : x ≠ z) (n : ℕ) :
    HasDerivAt (fun t : K => (t-z)⁻¹ ^ (n+1) / (-((n : K)+1)))
      ((x-z)⁻¹ ^ (n+2)) x := by
  have hn : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hd := ((hasDerivAt_inv (sub_ne_zero.mpr hx)).comp x ((hasDerivAt_id x).sub_const z))
  convert (hd.fun_pow (n+1)).div_const (-((n : K)+1)) using 1 <;> try rfl
  change _ = (↑(n+1) : K) * (x-z)⁻¹ ^ (n+1-1) * (-((x-z)^2)⁻¹ * 1) / (-((n : K)+1))
  simp only [show n+1-1=n by omega, Nat.cast_add, Nat.cast_one, mul_one]
  rw [pow_add, inv_pow]
  field_simp [hn, sub_ne_zero.mpr hx]
  <;> ring

/-- Real simple poles use the real logarithm, with its absolute-value convention. -/
theorem rational_simple_pole_real {x z : ℝ} (hx : x ≠ z) :
    HasDerivAt (fun t : ℝ => Real.log (t-z)) (x-z)⁻¹ x := by
  simpa [Function.comp_def] using (Real.hasDerivAt_log (sub_ne_zero.mpr hx)).comp x ((hasDerivAt_id x).sub_const z)

/-- Normalizing at an anchor makes the logarithm's argument equal to one there. -/
theorem rational_simple_pole_complex {x z anchor : ℂ} (ha : anchor ≠ z)
    (hc : (x-z)/(anchor-z) ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ => Complex.log ((t-z)/(anchor-z))) (x-z)⁻¹ x := by
  convert (Complex.hasDerivAt_log hc).comp x (((hasDerivAt_id x).sub_const z).div_const (anchor-z)) using 1
  · rfl
  · have hx : x-z ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hc)
    field_simp [sub_ne_zero.mpr ha, hx]

/-- Simple conjugate poles, kept together as a real quadratic denominator. -/
theorem rational_conjugate_pair {x a b A B : ℝ} (hb : b ≠ 0) :
    HasDerivAt
      (fun t => A * Real.log ((t-a)^2+b^2) - 2*B*Real.arctan ((t-a)/b))
      ((2*A*(x-a) - 2*B*b)/((x-a)^2+b^2)) x := by
  have hden : (x-a)^2+b^2 ≠ 0 := by positivity
  have hd := (Real.hasDerivAt_log hden).comp x
    ((((hasDerivAt_id x).sub_const a).pow 2).add_const (b^2))
  have hs := (Real.hasDerivAt_arctan ((x-a)/b)).comp x (((hasDerivAt_id x).sub_const a).div_const b)
  convert (hd.const_mul A).sub (hs.const_mul (2*B)) using 1
  · rfl
  · have h₂ : 1 + ((x-a)/b)^2 = ((x-a)^2+b^2)/b^2 := by
      field_simp [hb]
      <;> ring
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, id_eq, Function.comp_apply]
    rw [h₂]
    field_simp [hb, hden]
    <;> ring

/-- Intersect the conic with the line through a fixed point on it; this is the
explicit inverse of the slope parameter, without a quadratic root. -/
theorem conic_slope_inverse {p₀ p₁ p₂ x y a b v : K}
    (ha : b^2 = p₀ + p₁*a + p₂*a^2) (hx : y^2 = p₀ + p₁*x + p₂*x^2)
    (hv : y = b + v*(x-a)) (hxa : x ≠ a) (hv₂ : v^2 ≠ p₂) :
    x = a + (p₁ + 2*p₂*a - 2*b*v)/(v^2-p₂) := by
  rw [hv] at hx
  have hk : (x-a) * ((x-a)*(v^2-p₂) - (p₁+2*p₂*a-2*b*v)) = 0 := by
    linear_combination hx - ha
  have h := (mul_eq_zero.mp hk).resolve_left (sub_ne_zero.mpr hxa)
  field_simp [sub_ne_zero.mpr hv₂]
  linear_combination h

/-- Remove a repeated real irreducible quadratic pole without factoring it.
For denominator order `n + 1`, the residual has order `n`. -/
theorem rational_quadratic_raise {x a b : ℝ} (hb : b ≠ 0) (n : ℕ) (hn : 0 < n) :
    let Q (t : ℝ) := (t-a)^2+b^2
    HasDerivAt (fun t => (t-a) / (2 * n * b^2 * Q t ^ n))
      ((Q x)⁻¹ ^ (n+1) + (1-2*n)/(2*n*b^2)*(Q x)⁻¹ ^ n) x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  dsimp only
  let Q (t : ℝ) := (t-a)^2+b^2
  have hx : Q x ≠ 0 := by dsimp [Q]; positivity
  have h := (hasDerivAt_id x).sub_const a
  have hQ : HasDerivAt Q (2*(x-a)) x := by
    simpa [Q] using (h.fun_pow 2).add_const (b^2)
  have hd := (h.fun_div (hQ.fun_pow n) (pow_ne_zero _ hx)).div_const (2*n*b^2)
  convert hd using 1
  · funext t
    change (t-a)/(2*n*b^2*Q t^n) = (t-a)/Q t^n/(2*n*b^2)
    rw [div_div, mul_comm (Q t ^ n)]
  change _ = (1 * Q x ^ n - (x-a) * (n * Q x ^ (n-1) * (2*(x-a)))) / (Q x ^ n)^2 / (2*n*b^2)
  rw [inv_pow, inv_pow, pow_succ (Q x) n]
  have he : Q x ^ (n-1) * Q x = Q x ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [← eq_div_iff_mul_eq hx] at he
  rw [he]
  field_simp [hx, pow_ne_zero n hx, hb, hn']
  unfold Q
  ring

/-- A genuine secant of a nonsingular conic has a finite inverse coordinate.
Thus the displayed denominator cannot vanish at the original regular point. -/
theorem conic_secant_denominator_ne_zero {p₀ p₁ p₂ x y a b v : K}
    (ha : b^2 = p₀ + p₁*a + p₂*a^2) (hx : y^2 = p₀ + p₁*x + p₂*x^2)
    (hv : y = b + v*(x-a)) (hxa : x ≠ a) (hd : p₁^2-4*p₀*p₂ ≠ 0) :
    v^2-p₂ ≠ 0 := by
  intro hs
  have hp₂ : v^2 = p₂ := sub_eq_zero.mp hs
  have hEq : p₁+2*p₂*a-2*b*v = 0 := by
    have h : (x-a)*(p₁+2*p₂*a-2*b*v) = 0 := by
      rw [hv] at hx
      linear_combination ha - hx + (x-a)^2*hp₂
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxa)
  apply hd
  have he : p₁ = 2*b*v-2*p₂*a := by linear_combination hEq
  rw [he]
  linear_combination 4*p₂*ha + 4*b^2*hp₂ + 4*p₂*a*hEq

/-- The conic parametrization turns `dt / Y` into
`−2 dv / (v² − p₂)` in the secant coordinate. -/
theorem hasDerivAt_conic_slope {Y : K → K} {p₀ p₁ p₂ x a b v : K}
    (ha : b^2 = p₀ + p₁*a + p₂*a^2) (hx : Y x ^ 2 = p₀ + p₁*x + p₂*x^2)
    (hv : Y x = b + v*(x-a)) (hxa : x ≠ a) (hy : Y x ≠ 0)
    (hd : HasDerivAt Y ((p₁ + 2*p₂*x)/(2*Y x)) x) :
    HasDerivAt (fun t => (Y t-b)/(t-a)) ((p₂-v^2)/(2*Y x)) x := by
  have he : ((p₁ + 2*p₂*x) - 2*v*Y x) = (p₂-v^2)*(x-a) := by
    have h : (x-a) * (p₁+2*p₂*x-2*v*Y x-(p₂-v^2)*(x-a)) = 0 := by
      rw [hv] at hx ⊢
      linear_combination -(hx-ha)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hxa))
  refine ((hd.sub_const b).fun_div ((hasDerivAt_id x).sub_const a) (sub_ne_zero.mpr hxa)).congr_deriv ?_
  change ((_ / _) * _ - _ * 1) / _ = _
  simp only [id_eq]
  rw [hv, add_sub_cancel_left]
  have he' := he
  rw [hv] at he'
  field_simp [sub_ne_zero.mpr hxa, hy, show b + v*(x-a) ≠ 0 from hv ▸ hy]
  linear_combination he'

/-- Compose a rational primitive with the conic slope, giving an
antiderivative on the original sheet. -/
theorem conic_rational_terminal {F Y : K → K} {p₀ p₁ p₂ x a b v r : K}
    (ha : b^2 = p₀ + p₁*a + p₂*a^2) (hx : Y x ^ 2 = p₀ + p₁*x + p₂*x^2)
    (hv : Y x = b + v*(x-a)) (hxa : x ≠ a) (hy : Y x ≠ 0) (hv₂ : v^2 ≠ p₂)
    (hd : HasDerivAt Y ((p₁ + 2*p₂*x)/(2*Y x)) x)
    (hF : HasDerivAt F (-2*r/(v^2-p₂)) v) :
    HasDerivAt (fun t => F ((Y t-b)/(t-a))) (r/Y x) x := by
  have hv' : (Y x-b)/(x-a) = v := by
    rw [hv, add_sub_cancel_left, mul_div_cancel_right₀ v (sub_ne_zero.mpr hxa)]
  rw [← hv'] at hF
  nth_rw 1 [hv'] at hF
  refine (hF.comp x (hasDerivAt_conic_slope ha hx hv hxa hy hd)).congr_deriv ?_
  field_simp [sub_ne_zero.mpr hv₂, hy]
  ring

/-- Linear numerator over a repeated real quadratic. The odd term is
algebraic and the even term leaves just a lower-order constant numerator. -/
theorem rational_quadratic_linear_raise {x a b A B : ℝ} (hb : b ≠ 0) (n : ℕ) (hn : 0 < n) :
    let Q (t : ℝ) := (t-a)^2+b^2
    HasDerivAt (fun t => -A / (2*n*Q t^n) + B*(t-a)/(2*n*b^2*Q t^n))
      ((A*(x-a)+B)*(Q x)⁻¹^(n+1) + B*(1-2*n)/(2*n*b^2)*(Q x)⁻¹^n) x := by
  let Q (t : ℝ) := (t-a)^2+b^2
  have hx : Q x ≠ 0 := by dsimp [Q]; positivity
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hQ : HasDerivAt Q (2*(x-a)) x := by
    simpa [Q] using (((hasDerivAt_id x).sub_const a).fun_pow 2).add_const (b^2)
  have hinv : HasDerivAt (fun t => -A / (2*n*Q t^n))
      (A*(x-a)*(Q x)⁻¹^(n+1)) x := by
    have h := ((hasDerivAt_zpow (-n : ℤ) (Q x) (Or.inl hx)).comp x hQ).const_mul (-A/(2*n))
    have h' : HasDerivAt (fun t => (-A/(2*n))*(Q t ^ n)⁻¹)
        ((-A/(2*n))*(-(n : ℝ)*(Q x ^ (n+1))⁻¹*(2*(x-a)))) x := by
      simpa only [Int.cast_neg, Int.cast_natCast, show -(n : ℤ)-1 = -((n+1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, Function.comp_apply] using h
    convert h' using 1
    · funext t
      simp only [div_eq_mul_inv, mul_inv, mul_assoc]
    · rw [inv_pow]
      field_simp [hx, hn₀]
  have hd := (rational_quadratic_raise (x := x) (a := a) hb n hn).const_mul B
  convert (hinv.fun_add hd) using 1
  · funext t
    rw [mul_div_assoc]
  · ring

/-- The real quadratic primitive keeps the complete irreducible denominator
in every algebraic term. The base uses only a real logarithm and arctangent. -/
noncomputable def realQuadraticPowerPrimitive (a b : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, A, B, t => (A/2)*Real.log ((t-a)^2+b^2) + (B/b)*Real.arctan ((t-a)/b)
  | n+1, A, B, t =>
    let j : ℝ := (n+1 : ℕ)
    let Q := (t-a)^2+b^2
    (-A)/(2*j*Q^(n+1)) + B*(t-a)/(2*j*b^2*Q^(n+1)) -
      realQuadraticPowerPrimitive a b n 0 (B*(1-2*j)/(2*j*b^2)) t

/-- The recurrence lowers the quadratic order, leaving the quadratic whole. -/
theorem hasDerivAt_realQuadraticPowerPrimitive {a b : ℝ} (hb : b ≠ 0) (n : ℕ) (A B x : ℝ) :
    HasDerivAt (realQuadraticPowerPrimitive a b n A B)
      ((A*(x-a)+B)*((x-a)^2+b^2)⁻¹^(n+1)) x := by
  induction n generalizing A B with
  | zero =>
    have h := rational_conjugate_pair (x := x) (a := a) (A := A/2) (B := -B/(2*b)) hb
    refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
    · rw [realQuadraticPowerPrimitive]
      field_simp [hb]
      ring
    · simp only [zero_add, pow_one, div_eq_mul_inv]
      congr 1
      field_simp [hb]
      ring
  | succ n ih =>
    have h := (rational_quadratic_linear_raise (x := x) (a := a) (A := A) (B := B)
      hb (n+1) (Nat.succ_pos n)).fun_sub (ih 0 (B*(1-2*((n+1 : ℕ) : ℝ))/(2*((n+1 : ℕ) : ℝ)*b^2)))
    refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
    · rw [realQuadraticPowerPrimitive]
    · dsimp only; ring

/-- An arbitrary linear numerator over a positive quadratic power has a
real primitive with the quadratic kept whole. -/
theorem rational_quadratic_terminal {a b : ℝ} (hb : b ≠ 0) (n : ℕ) (A B : ℝ) :
    let Q (t : ℝ) := (t-a)^2+b^2
    ∃ F : ℝ → ℝ, ∀ x, HasDerivAt F ((A*(x-a)+B)*(Q x)⁻¹^(n+1)) x :=
  ⟨realQuadraticPowerPrimitive a b n A B, hasDerivAt_realQuadraticPowerPrimitive hb n A B⟩

/-- Full real irreducible quadratic with arbitrary leading coefficient and
linear numerator. Completing the square is the only normalization. -/
theorem rational_irreducible_quadratic {a b c : ℝ} (ha : a ≠ 0) (hd : b^2 < 4*a*c)
    (n : ℕ) (U V : ℝ) :
    ∃ F : ℝ → ℝ, ∀ x, HasDerivAt F ((U*x+V)/(a*x^2+b*x+c)^(n+1)) x := by
  let center := -b/(2*a)
  let scale := Real.sqrt ((4*a*c-b^2)/(4*a^2))
  have hp : 0 < (4*a*c-b^2)/(4*a^2) := div_pos (sub_pos.mpr hd) (by positivity)
  have hscale : scale ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hQ (x : ℝ) : a*x^2+b*x+c = a*((x-center)^2+scale^2) := by
    dsimp [center,scale]
    rw [Real.sq_sqrt hp.le]
    field_simp [ha]
    ring
  obtain ⟨F,hF⟩ := rational_quadratic_terminal (a := center) hscale n U (U*center+V)
  refine ⟨fun t => F t / a^(n+1), fun x => ((hF x).div_const _).congr_deriv ?_⟩
  rw [hQ,mul_pow,inv_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end OSR.RubiExtension.Toolkit
