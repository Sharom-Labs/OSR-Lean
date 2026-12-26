module

public import OSR.Toolkit.BranchCuts
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubicBinomialSquareRoot
import OSR.Toolkit.RealCubicBinomialSquareRoot
import OSR.Toolkit.SqrtRatio

/-!
# The antiderivative of `√(a + b x² + c x⁴)/(d + e x⁴)` for `c d + a e = 0`

Over any field with derivatives, then over ℂ and ℝ. With `σ` and `τ` the two values `b ± √(b² - 4 a c)`, so `σ + τ = 2 b` and `σ τ = 4 a c`, the antiderivative has
one term for each of them: an inverse function with the slope `(1 + ε u²)⁻¹` at `u = ρ x (τ + 2 c x²)/(k √(a + b x² + c x⁴))`, where `ρ² = ε σ`
and `k² = -8 a c`. Here `1 + ε u²` is the rational function `(σ/a) (a - c x⁴)/(σ + 2 c x²)`.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {K : Type} [Field K] {ε a b c k r t ρ σ τ : K}

/-- The denominator squared plus or minus the numerator squared. -/
theorem quartic_trinomial_square_root_square (hs : σ + τ = 2 * b) (hp : σ * τ = 4 * a * c) (hρ : ρ ^ 2 = ε * σ) (hε : ε ^ 2 = 1) (hk : k ^ 2 = -8 * a * c)
    (hr : r ^ 2 = a + b * t ^ 2 + c * t ^ 4) :
    (k * r) ^ 2 + ε * (ρ * t * (τ + 2 * c * t ^ 2)) ^ 2 = -2 * σ * (τ + 2 * c * t ^ 2) * (a - c * t ^ 4) := by
  have h1 : (k * r) ^ 2 + ε * (ρ * t * (τ + 2 * c * t ^ 2)) ^ 2 = -8 * a * c * (a + b * t ^ 2 + c * t ^ 4) + σ * t ^ 2 * (τ + 2 * c * t ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, hk, hr, hρ]
    linear_combination σ * t ^ 2 * (τ + 2 * c * t ^ 2) ^ 2 * hε
  rw [h1]
  linear_combination 4 * a * c * t ^ 2 * hs + (2 * a + 2 * c * t ^ 4 + τ * t ^ 2) * hp

/-- The linear factor of the square of the trinomial's root in `x²` is not 0 where the trinomial is not 0. -/
theorem quartic_trinomial_factor_ne_zero (hs : σ + τ = 2 * b) (hp : σ * τ = 4 * a * c) (h : 4 * c * (a + b * t ^ 2 + c * t ^ 4) ≠ 0) : τ + 2 * c * t ^ 2 ≠ 0 :=
  fun h0 => h (by linear_combination (σ + 2 * c * t ^ 2) * h0 - hp - 2 * c * t ^ 2 * hs)

/-- One plus or minus the square of the argument is a rational function. -/
theorem one_add_quartic_trinomial_square_root_sq (hs : σ + τ = 2 * b) (hp : σ * τ = 4 * a * c) (hρ : ρ ^ 2 = ε * σ) (hε : ε ^ 2 = 1) (hk : k ^ 2 = -8 * a * c)
    (hr : r ^ 2 = a + b * t ^ 2 + c * t ^ 4) (r0 : r ≠ 0) (a0 : a ≠ 0) (c0 : c ≠ 0) (n2 : (2 : K) ≠ 0) :
    σ + 2 * c * t ^ 2 ≠ 0 ∧ 1 + ε * (ρ * t * (τ + 2 * c * t ^ 2) * (k * r)⁻¹) ^ 2 = σ * a⁻¹ * (a - c * t ^ 4) * (σ + 2 * c * t ^ 2)⁻¹ := by
  have n4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 n2
  have n8 : (-8 : K) ≠ 0 := by rw [show (-8 : K) = -(2 ^ 3) by norm_num]; exact neg_ne_zero.2 (pow_ne_zero 3 n2)
  have k0 : k ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero n8 a0) c0 (by rw [← hk, h0]; ring)
  have T0 : 4 * c * (a + b * t ^ 2 + c * t ^ 4) ≠ 0 := by rw [← hr]; exact mul_ne_zero (mul_ne_zero n4 c0) (pow_ne_zero 2 r0)
  have y0 : σ + 2 * c * t ^ 2 ≠ 0 := quartic_trinomial_factor_ne_zero (σ := τ) (by linear_combination hs) (by linear_combination hp) T0
  have e := quartic_trinomial_square_root_square (t := t) hs hp hρ hε hk hr
  have D0 : k * r ≠ 0 := mul_ne_zero k0 r0
  refine ⟨y0, ?_⟩
  have h1 : 1 + ε * (ρ * t * (τ + 2 * c * t ^ 2) * (k * r)⁻¹) ^ 2 = ((k * r) ^ 2 + ε * (ρ * t * (τ + 2 * c * t ^ 2)) ^ 2) * ((k * r) ^ 2)⁻¹ := by field_simp
  have h2 : (k * r) ^ 2 * (σ + 2 * c * t ^ 2)⁻¹ = -2 * a * (τ + 2 * c * t ^ 2) := by
    rw [← div_eq_mul_inv, div_eq_iff y0, mul_pow, hk, hr]
    linear_combination (4 * a * c * t ^ 2) * hs + 2 * a * hp
  rw [h1, e, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 D0)]
  rw [show σ * a⁻¹ * (a - c * t ^ 4) * (σ + 2 * c * t ^ 2)⁻¹ * (k * r) ^ 2 = σ * a⁻¹ * (a - c * t ^ 4) * ((k * r) ^ 2 * (σ + 2 * c * t ^ 2)⁻¹) by ring, h2]
  field_simp

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- **One term of the antiderivative**, for a function `F` with the slope `(1 + ε u²)⁻¹`. -/
theorem hasDerivAt_quartic_trinomial_square_root_term {F S : 𝕜 → 𝕜} {ε a b c d k r' t ρ σ τ : 𝕜} {U : Set 𝕜} (hU : (0 : 𝕜) ∉ U)
    (hF : ∀ u, 1 + ε * u ^ 2 ∈ U → HasDerivAt F (1 + ε * u ^ 2)⁻¹ u) (hs : σ + τ = 2 * b) (hp : σ * τ = 4 * a * c) (hρ : ρ ^ 2 = ε * σ) (hε : ε ^ 2 = 1)
    (hk : k ^ 2 = -8 * a * c) (a0 : a ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (hS : HasDerivAt S r' t) (r0 : S t ≠ 0) (hr : S t ^ 2 = a + b * t ^ 2 + c * t ^ 4)
    (hr' : 2 * S t * r' = 2 * b * t + 4 * c * t ^ 3) (m0 : a - c * t ^ 4 ≠ 0)
    (h : 1 + ε * (ρ * t * (τ + 2 * c * t ^ 2) * (k * S t)⁻¹) ^ 2 ∈ U) :
    HasDerivAt (fun v => -ε * a * ρ * (k * d)⁻¹ * F (ρ * v * (τ + 2 * c * v ^ 2) * (k * S v)⁻¹))
      (a * (a + σ * t ^ 2 + c * t ^ 4) * (2 * d * S t * (a - c * t ^ 4))⁻¹) t := by
  have dN : HasDerivAt (fun v => ρ * v * (τ + 2 * c * v ^ 2)) (ρ * (τ + 6 * c * t ^ 2)) t := by
    refine (((hasDerivAt_id' t).const_mul ρ).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul (2 * c)).const_add τ)).congr_deriv ?_
    push_cast; ring
  have k0 : k ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero (by norm_num : (-8 : 𝕜) ≠ 0) a0) c0 (by rw [← hk, h0]; ring)
  have s0 : σ ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) a0) c0 (by rw [← hp, h0, zero_mul])
  have z0 : τ + 2 * c * t ^ 2 ≠ 0 := quartic_trinomial_factor_ne_zero hs hp (by rw [← hr]; exact mul_ne_zero (mul_ne_zero (by norm_num) c0) (pow_ne_zero 2 r0))
  refine ((hasDerivAt_quotient_of_mem hU hF dN (hS.const_mul k) (mul_ne_zero k0 r0) h).const_mul _).congr_deriv ?_
  rw [quartic_trinomial_square_root_square hs hp hρ hε hk hr]
  have h1 : r' = (b * t + 2 * c * t ^ 3) * (S t)⁻¹ := by field_simp; linear_combination 2⁻¹ * hr'
  have h2 : (τ + 6 * c * t ^ 2) * S t ^ 2 - t * (τ + 2 * c * t ^ 2) * (b * t + 2 * c * t ^ 3) = (τ + 2 * c * t ^ 2) * (a + σ * t ^ 2 + c * t ^ 4) := by
    rw [hr]; linear_combination (-2 * c * t ^ 4) * hs + (-t ^ 2) * hp
  have h3 : ε * ρ * ρ = σ := by linear_combination ε * hρ + σ * hε
  rw [h1]
  generalize S t = r at *
  generalize a - c * t ^ 4 = M at *
  have e : ρ * (τ + 6 * c * t ^ 2) * (k * r) - ρ * t * (τ + 2 * c * t ^ 2) * (k * ((b * t + 2 * c * t ^ 3) * r⁻¹)) =
      ρ * k * r⁻¹ * ((τ + 2 * c * t ^ 2) * (a + σ * t ^ 2 + c * t ^ 4)) := by
    rw [← h2]; field_simp
  rw [e]
  generalize τ + 2 * c * t ^ 2 = Z at *
  generalize a + σ * t ^ 2 + c * t ^ 4 = Y at *
  have e2 : -ε * a * ρ * (k * d)⁻¹ * (ρ * k * r⁻¹ * (Z * Y) * (-2 * σ * Z * M)⁻¹) = (ε * ρ * ρ) * (a * Y * (2 * d * r * σ * M)⁻¹) := by field_simp
  rw [e2, h3]
  field_simp

/-- The two terms add up to the integrand. -/
theorem quartic_trinomial_square_root_sum {a b c d e r t σ τ : 𝕜} (hs : σ + τ = 2 * b) (h : c * d + a * e = 0) (a0 : a ≠ 0) (d0 : d ≠ 0) (r0 : r ≠ 0)
    (hr : r ^ 2 = a + b * t ^ 2 + c * t ^ 4) (J0 : d + e * t ^ 4 ≠ 0) :
    a - c * t ^ 4 ≠ 0 ∧ a * (a + σ * t ^ 2 + c * t ^ 4) * (2 * d * r * (a - c * t ^ 4))⁻¹ + a * (a + τ * t ^ 2 + c * t ^ 4) * (2 * d * r * (a - c * t ^ 4))⁻¹ =
      r * (d + e * t ^ 4)⁻¹ := by
  have J : d + e * t ^ 4 = d * a⁻¹ * (a - c * t ^ 4) := by field_simp; linear_combination t ^ 4 * h
  have m0 : a - c * t ^ 4 ≠ 0 := fun h => J0 (by rw [J, h, mul_zero])
  refine ⟨m0, ?_⟩
  rw [J]
  generalize a - c * t ^ 4 = M at *
  field_simp
  linear_combination t ^ 2 * hs - 2 * hr

/-- The derivative of the principal square root of a function with a value off the cut. -/
theorem hasDerivAt_complex_sqrt_of_mem_slitPlane {U : ℂ → ℂ} {U' t : ℂ} (hU : HasDerivAt U U' t) (h : U t ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt (U t) ≠ 0 ∧ ∃ W', HasDerivAt (fun v => ComplexFunctions.sqrt (U v)) W' t ∧ 2 * ComplexFunctions.sqrt (U t) * W' = U' := by
  have h0 := Complex.slitPlane_ne_zero h
  have w0 : ComplexFunctions.sqrt (U t) ≠ 0 := fun h => h0 ((complex_sqrt_eq_zero _).1 h)
  have h2 := complex_sqrt_sq (U t)
  simp only [ComplexFunctions.sqrt] at h2 w0 ⊢
  refine ⟨w0, _, hU.cpow_const h, ?_⟩
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  generalize U t ^ (_ : ℂ) = w at *
  rw [← h2]
  field_simp

/-- The listed expressions are defined near every point and vary: `ε = 1` for `arctan` and `ε = -1` for `arctanh`. -/
theorem quartic_trinomial_square_root_varies {ε a b c k t ρ σ τ : ℂ} (hs : σ + τ = 2 * b) (hp : σ * τ = 4 * a * c) (hρ : ρ ^ 2 = ε * σ) (hε : ε ^ 2 = 1)
    (hk : k ^ 2 = -8 * a * c) (a0 : a ≠ 0) (c0 : c ≠ 0)
    (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 + c * v ^ 4 ∈ Complex.slitPlane ∨ a + b * v ^ 2 + c * v ^ 4 = 0) :
    (∀ᶠ v in 𝓝[≠] t, a + b * v ^ 2 + c * v ^ 4 ∈ Complex.slitPlane ∧ ComplexFunctions.sqrt (a + b * v ^ 2 + c * v ^ 4) ≠ 0) ∧
      HasNonzeroDerivativeNear t (fun v => 1 + ε * (ρ * v * (τ + 2 * c * v ^ 2) * (k * ComplexFunctions.sqrt (a + b * v ^ 2 + c * v ^ 4))⁻¹) ^ 2) := by
  have hid : HasNonzeroDerivativeNear t (fun v => v) := ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩
  have hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v : ℂ => v) v := .of_forall fun v => differentiableAt_id
  have s0 : σ ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) a0) c0 (by rw [← hp, h0, zero_mul])
  have P0 := hid.eventually_eval_ne_zero hd .X 1 (by simp)
  have P1 := hid.eventually_eval_ne_zero hd (.C a + .C b * .X ^ 2 + .C c * .X ^ 4) 0 (by simp [a0])
  have P2 := hid.eventually_eval_ne_zero hd (.C a + .C σ * .X ^ 2 + .C c * .X ^ 4) 0 (by simp [a0])
  simp only [Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at P0 P1 P2
  have near : ∀ᶠ v in 𝓝[≠] t, a + b * v ^ 2 + c * v ^ 4 ∈ Complex.slitPlane ∧ ComplexFunctions.sqrt (a + b * v ^ 2 + c * v ^ 4) ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hu, P1] with v h1 h2
    exact ⟨h1.resolve_right h2, fun h => h2 ((complex_sqrt_eq_zero _).1 h)⟩
  have E := fun v (hv : ComplexFunctions.sqrt (a + b * v ^ 2 + c * v ^ 4) ≠ 0) =>
    one_add_quartic_trinomial_square_root_sq hs hp hρ hε hk (complex_sqrt_sq (a + b * v ^ 2 + c * v ^ 4)) hv a0 c0 two_ne_zero
  refine ⟨near, hid.of_eventually_comp (g := fun v => σ * a⁻¹ * (a - c * v ^ 4) * (σ + 2 * c * v ^ 2)⁻¹)
    (g' := fun v => σ * a⁻¹ * (-4 * c * v * (a + σ * v ^ 2 + c * v ^ 4)) * ((σ + 2 * c * v ^ 2) ^ 2)⁻¹) ?_ (near.mono fun v hv => (E v hv.2).2)⟩
  filter_upwards [near, P0, P2] with v hv v0 y0
  have z0 := (E v hv.2).1
  have d1 : HasDerivAt (fun v : ℂ => σ * a⁻¹ * (a - c * v ^ 4)) (σ * a⁻¹ * (-(c * (4 * v ^ 3)))) v := by
    simpa using (((hasDerivAt_id' v).fun_pow 4).const_mul c).const_sub a |>.const_mul (σ * a⁻¹)
  have d2 : HasDerivAt (fun v : ℂ => σ + 2 * c * v ^ 2) (2 * c * (2 * v)) v := by
    simpa using (((hasDerivAt_id' v).fun_pow 2).const_mul (2 * c)).const_add σ
  refine ⟨(d1.fun_mul (d2.fun_inv z0)).congr_deriv ?_, ?_⟩
  · generalize hZ : σ + 2 * c * v ^ 2 = Z at *
    field_simp
    rw [← hZ]
    ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero s0 (inv_ne_zero a0)) (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) c0) v0) y0)) (inv_ne_zero (pow_ne_zero 2 z0))

/-- A quartic trinomial in `x²` without a double root that is nowhere negative near a point is positive there. -/
theorem quartic_trinomial_pos_of_eventually_nonneg {a b c t : ℝ} (a0 : a ≠ 0) (hd : b ^ 2 - 4 * a * c ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, 0 ≤ a + b * v ^ 2 + c * v ^ 4) : 0 < a + b * t ^ 2 + c * t ^ 4 := by
  refine lt_of_le_of_ne h.self_of_nhds fun e => ?_
  have hA : HasDerivAt (fun v : ℝ => a + b * v ^ 2 + c * v ^ 4) (2 * b * t + 4 * c * t ^ 3) t := by
    refine (((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul c)).congr_deriv ?_
    push_cast; ring
  have hm : IsLocalMin (fun v : ℝ => a + b * v ^ 2 + c * v ^ 4) t := by filter_upwards [h] with v hv; rwa [← e]
  have h0 := hm.hasDerivAt_eq_zero hA
  rcases mul_eq_zero.1 (show t * (b + 2 * c * t ^ 2) = 0 by linear_combination 2⁻¹ * h0) with rfl | h1
  · exact a0 (by linear_combination -e)
  · exact hd (by linear_combination 4 * c * e + (b + 2 * c * t ^ 2) * h1)

/-- **The real antiderivative**, with a logarithm that continues the inverse hyperbolic tangent past `±1`. It holds at every point where the
trinomial is positive and the denominator is not 0. -/
theorem real_quartic_trinomial_square_root {a b c d e k q ρ₁ ρ₂ t : ℝ} (hq : q ^ 2 = b ^ 2 - 4 * a * c) (h1 : ρ₁ ^ 2 = b + q) (h2 : ρ₂ ^ 2 = -1 * b + q)
    (hk : k ^ 2 = -8 * a * c) (h : c * d + a * e = 0) (a0 : a ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (hu : 0 < a + b * t ^ 2 + c * t ^ 4) (J0 : d + e * t ^ 4 ≠ 0) :
    1 + ρ₂ * t * (b + q + 2 * c * t ^ 2) * (k * √(a + b * t ^ 2 + c * t ^ 4))⁻¹ ≠ 0 ∧
    1 + -1 * (ρ₂ * t * (b + q + 2 * c * t ^ 2) * (k * √(a + b * t ^ 2 + c * t ^ 4))⁻¹) ≠ 0 ∧
    HasDerivAt (fun v => -1 * a * ρ₁ * (k * d)⁻¹ * Real.arctan (ρ₁ * v * (b + -1 * q + 2 * c * v ^ 2) * (k * √(a + b * v ^ 2 + c * v ^ 4))⁻¹) +
        a * ρ₂ * (k * d)⁻¹ * (2⁻¹ * Real.log ((1 + ρ₂ * v * (b + q + 2 * c * v ^ 2) * (k * √(a + b * v ^ 2 + c * v ^ 4))⁻¹) *
          (1 + -1 * (ρ₂ * v * (b + q + 2 * c * v ^ 2) * (k * √(a + b * v ^ 2 + c * v ^ 4))⁻¹))⁻¹)))
      (√(a + b * t ^ 2 + c * t ^ 4) * (d + e * t ^ 4)⁻¹) t := by
  have r0 : √(a + b * t ^ 2 + c * t ^ 4) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hr : √(a + b * t ^ 2 + c * t ^ 4) ^ 2 = a + b * t ^ 2 + c * t ^ 4 := Real.sq_sqrt hu.le
  have hA : HasDerivAt (fun v : ℝ => a + b * v ^ 2 + c * v ^ 4) (2 * b * t + 4 * c * t ^ 3) t := by
    refine (((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul c)).congr_deriv ?_
    push_cast; ring
  have s1 : b + q + (b + -1 * q) = 2 * b := by ring
  have s2 : b + -1 * q + (b + q) = 2 * b := by ring
  have p1 : (b + q) * (b + -1 * q) = 4 * a * c := by linear_combination -hq
  have p2 : (b + -1 * q) * (b + q) = 4 * a * c := by linear_combination -hq
  have r1 : ρ₁ ^ 2 = 1 * (b + q) := by rw [h1, one_mul]
  have r2 : ρ₂ ^ 2 = -1 * (b + -1 * q) := by rw [h2]; ring
  obtain ⟨m0, sum⟩ := quartic_trinomial_square_root_sum s1 h a0 d0 r0 hr J0
  obtain ⟨y0, E⟩ := one_add_quartic_trinomial_square_root_sq s2 p2 r2 (by norm_num) hk hr r0 a0 c0 two_ne_zero
  have b0 : b + -1 * q ≠ 0 := fun h0 => mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) a0) c0 (by rw [← p2, h0, zero_mul])
  have hV : 1 + -1 * (ρ₂ * t * (b + q + 2 * c * t ^ 2) * (k * √(a + b * t ^ 2 + c * t ^ 4))⁻¹) ^ 2 ≠ 0 := by
    rw [E]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero b0 (inv_ne_zero a0)) m0) (inv_ne_zero y0)
  have n := hV
  rw [show 1 + -1 * (ρ₂ * t * (b + q + 2 * c * t ^ 2) * (k * √(a + b * t ^ 2 + c * t ^ 4))⁻¹) ^ 2 =
    (1 + ρ₂ * t * (b + q + 2 * c * t ^ 2) * (k * √(a + b * t ^ 2 + c * t ^ 4))⁻¹) *
      (1 + -1 * (ρ₂ * t * (b + q + 2 * c * t ^ 2) * (k * √(a + b * t ^ 2 + c * t ^ 4))⁻¹)) by ring] at n
  have hS := hA.sqrt hu.ne'
  have hr' : 2 * √(a + b * t ^ 2 + c * t ^ 4) * ((2 * b * t + 4 * c * t ^ 3) / (2 * √(a + b * t ^ 2 + c * t ^ 4))) = 2 * b * t + 4 * c * t ^ 3 :=
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero r0)
  have D1 := hasDerivAt_quartic_trinomial_square_root_term (U := {0}ᶜ) (by simp) (fun u _ => hasDerivAt_real_arctan_one_add_one_mul_sq u) s1 p1 r1 (by norm_num)
    hk a0 c0 d0 hS r0 hr hr' m0 (ne_of_gt (by positivity : (0 : ℝ) < _))
  have D2 := hasDerivAt_quartic_trinomial_square_root_term (U := {0}ᶜ) (by simp) (fun u hu => hasDerivAt_real_arctanh_logarithm u hu) s2 p2 r2 (by norm_num)
    hk a0 c0 d0 hS r0 hr hr' m0 hV
  refine ⟨left_ne_zero_of_mul n, right_ne_zero_of_mul n, ((D1.fun_add D2).congr_deriv sum).congr_of_eventuallyEq (.of_forall fun v => ?_)⟩
  dsimp only
  rw [neg_neg, one_mul]

end OSR.Toolkit
