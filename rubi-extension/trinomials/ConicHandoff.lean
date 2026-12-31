module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.ConicSubstitution
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.LinearQuadraticConic
public import OSR.RubiExtension.Toolkit.RationalIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.SqrtDeriv
import OSR.Toolkit.EulerSubstitutions

@[expose] public section

/-! # Rational-terminal handoffs for weighted even trinomials

The rational terminal is supplied by the shared toolkit. The proofs here
only express this family's residuals as regular rational germs.
-/
namespace OSR.RubiExtension.Trinomials.ConicHandoff

open Polynomial OSR.RubiExtension.Toolkit

section Rational
variable {K : Type} [NontriviallyNormedField K] {x : K}

private theorem coordinate : RationalGerm x (fun v : K => v) := by
  simpa only [eval_X] using RationalGerm.ofPolynomial (x := x) (X : Polynomial K)

private theorem numerator {u : K → K} {a b c d e f : K} (i j k : ℤ) (hu : RationalGerm x u)
    (hi : i < 0 → f * u x ≠ 0) (hj : j < 0 → a + b * (u x)^2 + c * (u x)^4 ≠ 0)
    (hk : k < 0 → d + e * (u x)^2 ≠ 0) :
    RationalGerm x (fun v => (f * u v)^i * (d + e * (u v)^2)^k * (a + b * (u v)^2 + c * (u v)^4)^j) := by
  have hu₂ : RationalGerm x (fun v => (u v)^2) := by
    simpa only [zpow_ofNat] using hu.zpow 2 (by omega)
  have hu₄ : RationalGerm x (fun v => (u v)^4) := by
    simpa only [zpow_ofNat] using hu.zpow 4 (by omega)
  exact ((hu.const_mul f).zpow i hi).mul
    (((RationalGerm.constant d).add (hu₂.const_mul e)).zpow k hk) |>.mul
    (((RationalGerm.constant a).add (hu₂.const_mul b) |>.add (hu₄.const_mul c)).zpow j hj)

/-- Integer powers give a rational germ as soon as every negative-order
base is nonzero. Positive powers may vanish. -/
theorem integer_germ {a b c d e f : K} (i j k : ℤ)
    (hi : i < 0 → f * x ≠ 0) (hj : j < 0 → a + b*x^2 + c*x^4 ≠ 0)
    (hk : k < 0 → d + e*x^2 ≠ 0) :
    RationalGerm x (fun v => (f*v)^i * (d + e*v^2)^k * (a + b*v^2 + c*v^4)^j) :=
  numerator i j k coordinate hi hj hk

end Rational

/-- Fixed integer orders close over the reals, without splitting an
irreducible denominator into complex factors. -/
theorem integer_primitive_real {a b c d e f x : ℝ} (i j k : ℤ)
    (hi : i < 0 → f * x ≠ 0) (hj : j < 0 → a + b*x^2 + c*x^4 ≠ 0)
    (hk : k < 0 → d + e*x^2 ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F ((f*x)^i * (d + e*x^2)^k * (a + b*x^2 + c*x^4)^j) x :=
  (integer_germ i j k hi hj hk).real_integral

/-- Fixed integer orders close over the complexes using the shared
principal logarithms based at the evaluation point. -/
theorem integer_primitive_complex {a b c d e f x : ℂ} (i j k : ℤ)
    (hi : i < 0 → f * x ≠ 0) (hj : j < 0 → a + b*x^2 + c*x^4 ≠ 0)
    (hk : k < 0 → d + e*x^2 ≠ 0) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((f*x)^i * (d + e*x^2)^k * (a + b*x^2 + c*x^4)^j) x :=
  (integer_germ i j k hi hj hk).complex_integral

section Chart
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

private theorem finite_chart {a b c d e f x : K} {Y : K → K} (i j k : ℤ)
    (hd : d ≠ 0) (he : e ≠ 0) {β : K} (hβ : β ^ 2 = d)
    (hs : Y x ^ 2 = d + e*x^2) (hy : Y x ≠ 0) (hβY : Y x + β ≠ 0)
    (hY : HasStrictDerivAt Y (e*x/Y x) x)
    (hi : i < 0 → f*x ≠ 0) (hj : j < 0 → a + b*x^2 + c*x^4 ≠ 0)
    (terminal : ∀ {z : K} {G : K → K}, RationalGerm z G → ∃ F : K → K, HasDerivAt F (G z) z) :
    ∃ F : K → K, HasDerivAt F ((f*x)^i * (d + e*x^2)^k * (a + b*x^2 + c*x^4)^j / Y x) x := by
  let z := Conic.finite e 0 β x (Y x)
  let u := Conic.finiteInverse e 0 β
  have hβ' : β ^ 2 = d + e * (0 : K)^2 := by simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using hβ
  have hreg : z ^ 2 ≠ e := Conic.finite_regular hd he hβ' hs hβY
  have hu : u z = x := Conic.finite_inverse hd he hβ' hs hβY
  have hU : RationalGerm z u := by
    unfold u Conic.finiteInverse
    have hx : RationalGerm z (fun v : K => v) := coordinate
    have hx₂ : RationalGerm z (fun v : K => v ^ 2) := RationalGerm.pow 2
    exact (RationalGerm.constant 0).add (((RationalGerm.constant (2*e*0)).sub (hx.const_mul (2*β))).div
      (hx₂.sub (RationalGerm.constant e)) (sub_ne_zero.mpr hreg))
  have hNum := numerator i j k hU (by simpa only [hu] using hi) (by simpa only [hu] using hj)
    (by rw [hu]; exact fun _ h => hy (sq_eq_zero_iff.mp (hs.trans h)))
  have hDen : RationalGerm z (fun v => e - v ^ 2) :=
    (RationalGerm.constant e).sub (RationalGerm.pow 2)
  obtain ⟨F,hF⟩ := terminal ((hNum.const_mul 2).div hDen (sub_ne_zero.mpr hreg.symm))
  have hZ := Conic.finite_strict_deriv hβ' hs hβY hy hY
  refine ⟨_, (hF.comp x hZ.hasDerivAt).congr_deriv ?_⟩
  change (2 * ((f * u z)^i * (d + e*(u z)^2)^k * (a + b*(u z)^2 + c*(u z)^4)^j) / (e-z^2)) *
    ((e-z^2)/(2*Y x)) = _
  rw [hu]
  field_simp [sub_ne_zero.mpr hreg.symm, hy, two_ne_zero]

private theorem infinity_chart {a b c d e f x ρ : K} {Y : K → K} (i j k : ℤ)
    (hd : d ≠ 0) (hρ : ρ ^ 2 = e) (hρ₀ : ρ ≠ 0)
    (hs : Y x ^ 2 = d + e*x^2) (hy : Y x ≠ 0)
    (hY : HasStrictDerivAt Y (e*x/Y x) x)
    (hi : i < 0 → f*x ≠ 0) (hj : j < 0 → a + b*x^2 + c*x^4 ≠ 0)
    (terminal : ∀ {z : K} {G : K → K}, RationalGerm z G → ∃ F : K → K, HasDerivAt F (G z) z) :
    ∃ F : K → K, HasDerivAt F ((f*x)^i * (d + e*x^2)^k * (a + b*x^2 + c*x^4)^j / Y x) x := by
  let z := Conic.infinity ρ x (Y x)
  let u := Conic.infinityInverse d ρ
  have hz : z ≠ 0 := Conic.infinity_regular hd hρ hs
  have hu : u z = x := Conic.infinity_inverse hd hρ₀ hρ hs
  have hU : RationalGerm z u := by
    unfold u Conic.infinityInverse
    have hX : RationalGerm z (fun v : K => v) := coordinate
    exact (hX.sub ((RationalGerm.constant d).div hX hz)).div_const (2*ρ)
  have hNum := numerator i j k hU (by simpa only [hu] using hi) (by simpa only [hu] using hj)
    (by rw [hu]; exact fun _ h => hy (sq_eq_zero_iff.mp (hs.trans h)))
  obtain ⟨F,hF⟩ := terminal (hNum.div (coordinate.const_mul ρ) (mul_ne_zero hρ₀ hz))
  have hZ := Conic.infinity_strict_deriv hρ hy hY
  refine ⟨_, (hF.comp x hZ.hasDerivAt).congr_deriv ?_⟩
  change ((f * u z)^i * (d + e*(u z)^2)^k * (a + b*(u z)^2 + c*(u z)^4)^j / (ρ*z)) *
    (ρ*z / Y x) = _
  rw [hu]
  field_simp [hρ₀, hz, hy]

omit [CharZero K] in
private theorem degenerate_chart {a b c d e f x y : K} (i j k : ℤ)
    (h : d = 0 ∨ e = 0) (hs : y ^ 2 = d + e*x^2) (hy : y ≠ 0)
    (hi : i < 0 → f*x ≠ 0) (hj : j < 0 → a + b*x^2 + c*x^4 ≠ 0)
    (terminal : ∀ {z : K} {G : K → K}, RationalGerm z G → ∃ F : K → K, HasDerivAt F (G z) z) :
    ∃ F : K → K, HasDerivAt F ((f*x)^i * (d + e*x^2)^k * (a + b*x^2 + c*x^4)^j / y) x := by
  have hNum := integer_germ i j k hi hj (fun _ hz => hy (sq_eq_zero_iff.mp (hs.trans hz)))
  rcases h with hd | _
  · have hx : x ≠ 0 := fun hx => hy (sq_eq_zero_iff.mp (by simpa [hx,hd] using hs))
    have hyx : (y / x) * x = y := div_mul_cancel₀ _ hx
    obtain ⟨F,hF⟩ := terminal (hNum.div (coordinate.const_mul (y / x)) (show (y / x) * x ≠ 0 by rwa [hyx]))
    exact ⟨F, by simpa only [hyx] using hF⟩
  · exact terminal (hNum.div_const y)

private theorem linear_quadratic_chart {a b c t ρ : K} {Y : K → K} (N D : Polynomial K) (k : ℤ)
    (hΔ : b ^ 2 - 4*a*c ≠ 0) (hρ : ρ ^ 2 = c) (hs : Y t ^ 2 = a + b*t + c*t^2)
    (hy : Y t ≠ 0) (hY : HasDerivAt Y ((b + 2*c*t) / (2*Y t)) t)
    (hD : D.eval t ≠ 0)
    (terminal : ∀ {z : K} {G : K → K}, RationalGerm z G → ∃ F : K → K, HasDerivAt F (G z) z) :
    ∃ F : K → K, HasDerivAt F ((N.eval t / D.eval t) * (a + b*t + c*t^2)^k / Y t) t := by
  let z := ρ*t + Y t
  let den := fun v => b + 2*ρ*v
  let u := fun v => (v^2-a) / den v
  obtain ⟨hd, hu', _, hkey⟩ := OSR.Toolkit.euler_substitution_of_sqrt_leading_coefficient hΔ hρ hs hy (y := z) rfl
  have hu : u z = t := by simpa only [u, den, div_eq_mul_inv, sub_eq_add_neg, neg_one_mul, add_comm (-a)] using hu'
  have hgD : RationalGerm z den := (RationalGerm.constant b).add (coordinate.const_mul (2*ρ))
  have hgU : RationalGerm z u := ((RationalGerm.pow 2).sub (RationalGerm.constant a)).div hgD hd
  have hgU₂ : RationalGerm z (fun v => u v^2) := by
    simpa only [zpow_ofNat] using hgU.zpow 2 (by omega)
  have hgQ : RationalGerm z (fun v => a + b*u v + c*u v^2) :=
    ((RationalGerm.constant a).add (hgU.const_mul b)).add (hgU₂.const_mul c)
  have hR := (hgU.poly_comp N).div (hgU.poly_comp D) (show D.eval (u z) ≠ 0 by rwa [hu])
  have hNum := hR.mul
    (hgQ.zpow k (by rw [hu]; exact fun _ h => hy (sq_eq_zero_iff.mp (hs.trans h))))
  obtain ⟨F,hF⟩ := terminal ((hNum.const_mul 2).div hgD hd)
  have hZ := ((hasDerivAt_id t).const_mul ρ).fun_add hY
  refine ⟨_, (hF.comp t hZ).congr_deriv ?_⟩
  change (2 * ((N.eval (u z) / D.eval (u z)) * (a + b*u z + c*u z^2)^k) / den z) * (ρ * 1 + (b + 2*c*t) / (2*Y t)) = _
  rw [hu, mul_one]
  have heq : 2 / den z * (ρ + (b + 2*c*t) / (2*Y t)) = (Y t)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hy).2
    simp only [div_eq_mul_inv]
    change 2 * (b + 2*ρ*z)⁻¹ * (ρ + (b + 2*c*t) * (2*Y t)⁻¹) * Y t = 1
    linear_combination hkey
  calc
    _ = ((N.eval t / D.eval t) * (a + b*t + c*t^2)^k) * (2 / den z * (ρ + (b + 2*c*t) / (2*Y t))) := by ring
    _ = _ := by rw [heq]; simp only [div_eq_mul_inv]

end Chart

/-- At a regular real source point for a single radical, one of the
written finite and infinity charts feeds the shared rational terminal.
The constant and monomial degeneracies are already rational on their local sheets. -/
theorem single_conic_primitive_real {a b c d e f x : ℝ} (i j k : ℤ)
    (hp : 0 < d + e*x^2)
    (hi : i < 0 → f*x ≠ 0) (hj : j < 0 → a + b*x^2 + c*x^4 ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      ((f*x)^(i : ℝ) * (d + e*x^2)^((k : ℝ) - 1/2) * (a + b*x^2 + c*x^4)^(j : ℝ)) x := by
  let Y := fun v => Real.sqrt (d + e*v^2)
  have hy : 0 < Y x := Real.sqrt_pos.2 hp
  have hsq : Y x ^ 2 = d + e*x^2 := Real.sq_sqrt hp.le
  have hD : HasStrictDerivAt (fun v => d + e*v^2) (e*x*2) x := by
    convert (((hasStrictDerivAt_id x).fun_pow 2).const_mul e).const_add d using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
      ring
  have hy' : HasStrictDerivAt Y (e*x/Y x) x := by
    refine ((Real.hasStrictDerivAt_sqrt hp.ne').comp x hD).congr_deriv ?_
    change 1 / (2*Y x) * (e*x*2) = _
    field_simp [hy.ne']
  have hh : ∃ F : ℝ → ℝ, HasDerivAt F ((f*x)^i * (d + e*x^2)^k * (a + b*x^2 + c*x^4)^j / Y x) x := by
    by_cases hdeg : d = 0 ∨ e = 0
    · exact degenerate_chart i j k hdeg hsq hy.ne' hi hj fun h => h.real_integral
    obtain ⟨hd, he⟩ := not_or.mp hdeg
    by_cases hd' : 0 < d
    · have hβ : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd'.le
      exact finite_chart i j k hd he hβ hsq hy.ne' (by positivity) hy' hi hj fun h => h.real_integral
    · have he' : 0 < e := by
        by_contra! nh
        linarith [mul_nonpos_of_nonpos_of_nonneg nh (sq_nonneg x)]
      exact infinity_chart i j k hd (Real.sq_sqrt he'.le) (Real.sqrt_pos.2 he').ne'
        hsq hy.ne' hy' hi hj fun h => h.real_integral
  obtain ⟨F,hF⟩ := hh
  refine ⟨F,hF.congr_deriv ?_⟩
  rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_sub hp, Real.rpow_intCast, ← Real.sqrt_eq_rpow]
  change _ = (f*x)^i * ((d + e*x^2)^k / Y x) * (a + b*x^2 + c*x^4)^j
  ring

private theorem complex_sqrt_sq (v : ℂ) : Complex.sqrt v ^ 2 = v := by
  exact Complex.cpow_nat_inv_pow v (n := 2) two_ne_zero

/-- The principal-complex infinity chart needs no sign test on the
constant slope. Only the moving source radical has a principal cut. -/
theorem single_conic_primitive_complex {a b c d e f x : ℂ} (i j k : ℤ)
    (hp : d + e*x^2 ∈ Complex.slitPlane)
    (hi : i < 0 → f*x ≠ 0) (hj : j < 0 → a + b*x^2 + c*x^4 ≠ 0) :
    ∃ F : ℂ → ℂ, HasDerivAt F
      ((f*x)^(i : ℂ) * (d + e*x^2)^((k : ℂ) - 1/2) * (a + b*x^2 + c*x^4)^(j : ℂ)) x := by
  let Y := fun v => Complex.sqrt (d + e*v^2)
  have hn := Complex.slitPlane_ne_zero hp
  have hsq : Y x ^ 2 = d + e*x^2 := complex_sqrt_sq _
  have hy : Y x ≠ 0 := fun h => hn (by rw [← hsq, h, zero_pow two_ne_zero])
  have hD : HasStrictDerivAt (fun v => d + e*v^2) (e*x*2) x := by
    convert (((hasStrictDerivAt_id x).fun_pow 2).const_mul e).const_add d using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
      ring
  have hInv : (d + e*x^2)^(-1 / 2 : ℂ) = (Y x)⁻¹ := by
    rw [show (-1 / 2 : ℂ) = -(2⁻¹) by norm_num, Complex.cpow_neg]
    rfl
  have hy' : HasStrictDerivAt Y (e*x/Y x) x := by
    refine ((Complex.hasStrictDerivAt_sqrt hp).comp x hD).congr_deriv ?_
    rw [hInv]
    field_simp [hy]
  have hh : ∃ F : ℂ → ℂ, HasDerivAt F ((f*x)^i * (d + e*x^2)^k * (a + b*x^2 + c*x^4)^j / Y x) x := by
    by_cases hdeg : d = 0 ∨ e = 0
    · exact degenerate_chart i j k hdeg hsq hy hi hj fun h => h.complex_integral
    obtain ⟨hd, he⟩ := not_or.mp hdeg
    have hρ : Complex.sqrt e ≠ 0 := fun h => he (by rw [← complex_sqrt_sq e, h, zero_pow two_ne_zero])
    exact infinity_chart i j k hd (complex_sqrt_sq _) hρ hsq hy hy' hi hj fun h => h.complex_integral
  obtain ⟨F,hF⟩ := hh
  refine ⟨F,hF.congr_deriv ?_⟩
  rw [Complex.cpow_intCast, Complex.cpow_intCast,
    show (k : ℂ) - 1/2 = (k : ℂ) + (-1/2) by ring, Complex.cpow_add _ _ hn,
    Complex.cpow_intCast, hInv]
  ring

/-- The general quadratic radical also closes by the rational terminal
on the real slope chart used after the square substitution. -/
theorem linear_quadratic_weight_primitive_real {a b c t : ℝ} (N D : Polynomial ℝ) (k : ℤ) (hΔ : b^2 - 4*a*c ≠ 0)
    (hc : 0 ≤ c) (hp : 0 < a + b*t + c*t^2) (hD : D.eval t ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F ((N.eval t / D.eval t) * (a + b*t + c*t^2)^k / Real.sqrt (a + b*t + c*t^2)) t := by
  have hQ : HasDerivAt (fun v => a + b*v + c*v^2) (b + 2*c*t) t := by
    have h := (((hasDerivAt_id t).const_mul b).const_add a).fun_add
      (((hasDerivAt_id t).fun_pow 2).const_mul c)
    convert h using 1
    · rfl
    · simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  exact linear_quadratic_chart (t := t) (Y := fun v => Real.sqrt (a + b*v + c*v^2)) N D k hΔ (Real.sq_sqrt hc) (Real.sq_sqrt hp.le)
    (Real.sqrt_pos.2 hp).ne' (hQ.sqrt hp.ne') hD fun h => h.real_integral

theorem linear_quadratic_primitive_real {a b c t : ℝ} (i k : ℤ) (hΔ : b^2 - 4*a*c ≠ 0)
    (hc : 0 ≤ c) (hp : 0 < a + b*t + c*t^2) (hi : i < 0 → t ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F (t^i * (a + b*t + c*t^2)^k / Real.sqrt (a + b*t + c*t^2)) t := by
  have h := LinearQuadraticConic.monomial_weight i t hi
  dsimp only at h
  obtain ⟨hD, hR⟩ := h
  obtain ⟨F, hF⟩ := linear_quadratic_weight_primitive_real (X^i.toNat) (X^(-i).toNat) k hΔ hc hp hD
  exact ⟨F, by simpa only [hR] using hF⟩

/-- A nonconstant monomial radical with zero intercept leaves one
quadratic radical in the square variable, whose residual is rationalized
before invoking the shared real terminal. -/
theorem zero_intercept_double_half_real {a b c e f x : ℝ} (j k l : ℤ)
    (hc : 0 ≤ c) (hΔ : b^2 - 4*a*c ≠ 0) (hp : 0 < a + b*(x^2) + c*(x^2)^2)
    (he : 0 < e) (hx : x ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F
      ((f*x)^(2*j : ℤ) * (e*x^2)^k * (a + b*(x^2) + c*(x^2)^2)^l /
        (Real.sqrt (e*x^2) * Real.sqrt (a + b*(x^2) + c*(x^2)^2))) x := by
  obtain ⟨F,hF⟩ := linear_quadratic_primitive_real (j + k - 1) l hΔ hc hp (fun _ => pow_ne_zero _ hx)
  let M := (x / |x|) * ((f^2)^j * e^k / (2*Real.sqrt e))
  have hxD : HasDerivAt (fun v => v^2) (2*x) x := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using (hasDerivAt_id x).fun_pow 2
  have hg := (hF.comp (h := fun v : ℝ => v^2) x hxD).const_mul M
  refine ⟨_, hg.congr_deriv ?_⟩
  have hr := Real.sqrt_pos.2 he
  have hs := Real.sqrt_pos.2 hp
  rw [Real.sqrt_mul he.le, Real.sqrt_sq_eq_abs, mul_zpow f, mul_zpow e, zpow_mul f, zpow_mul x,
    zpow_sub₀ (pow_ne_zero _ hx), zpow_add₀ (pow_ne_zero _ hx), zpow_one]
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, M, zpow_ofNat]
  field_simp [hx, abs_ne_zero.2 hx, hr.ne', hs.ne']

/-- The principal-complex quadratic chart also feeds a rational residual
to the shared terminal. The slope root is constant, so its radicand can lie on the cut. -/
theorem linear_quadratic_weight_primitive_complex {a b c t : ℂ} (N D : Polynomial ℂ) (k : ℤ) (hΔ : b^2 - 4*a*c ≠ 0)
    (hp : a + b*t + c*t^2 ∈ Complex.slitPlane) (hD : D.eval t ≠ 0) :
    ∃ F : ℂ → ℂ, HasDerivAt F ((N.eval t / D.eval t) * (a + b*t + c*t^2)^k / Complex.sqrt (a + b*t + c*t^2)) t := by
  let Q := fun v : ℂ => a + b*v + c*v^2
  let Y := fun v => Complex.sqrt (Q v)
  have hs : Y t ^ 2 = Q t := complex_sqrt_sq _
  have hy : Y t ≠ 0 := fun h => (Complex.slitPlane_ne_zero hp) (by change Q t = 0; rw [← hs, h, zero_pow two_ne_zero])
  have hQ : HasDerivAt Q (b + 2*c*t) t := by
    have h := (((hasDerivAt_id t).const_mul b).const_add a).fun_add
      (((hasDerivAt_id t).fun_pow 2).const_mul c)
    convert h using 1
    · rfl
    · simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hInv : (Q t)^(-1 / 2 : ℂ) = (Y t)⁻¹ := by
    rw [show (-1 / 2 : ℂ) = -(2⁻¹) by norm_num, Complex.cpow_neg]
    rfl
  have hY : HasDerivAt Y ((b + 2*c*t) / (2*Y t)) t := by
    refine ((Complex.hasDerivAt_sqrt hp).comp (h := Q) t hQ).congr_deriv ?_
    rw [hInv]
    field_simp [hy]
  exact linear_quadratic_chart (t := t) (Y := Y) N D k hΔ (complex_sqrt_sq c) hs hy hY hD
    fun h => h.complex_integral

theorem linear_quadratic_primitive_complex {a b c t : ℂ} (i k : ℤ) (hΔ : b^2 - 4*a*c ≠ 0)
    (hp : a + b*t + c*t^2 ∈ Complex.slitPlane) (hi : i < 0 → t ≠ 0) :
    ∃ F : ℂ → ℂ, HasDerivAt F (t^i * (a + b*t + c*t^2)^k / Complex.sqrt (a + b*t + c*t^2)) t := by
  have h := LinearQuadraticConic.monomial_weight i t hi
  dsimp only at h
  obtain ⟨hD, hR⟩ := h
  obtain ⟨F, hF⟩ := linear_quadratic_weight_primitive_complex (X^i.toNat) (X^(-i).toNat) k hΔ hp hD
  exact ⟨F, by simpa only [hR] using hF⟩

/-- The zero-intercept complex rule retains the phase of the moving
monomial radical, rather than replacing it by a separately chosen root. -/
theorem zero_intercept_double_half_complex {a b c e f x : ℂ} (j k l : ℤ)
    (hΔ : b^2 - 4*a*c ≠ 0) (hp : a + b*(x^2) + c*(x^2)^2 ∈ Complex.slitPlane)
    (he : e*x^2 ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, HasDerivAt F
      ((f*x)^(2*j : ℤ) * (e*x^2)^k * (a + b*(x^2) + c*(x^2)^2)^l /
        (Complex.sqrt (e*x^2) * Complex.sqrt (a + b*(x^2) + c*(x^2)^2))) x := by
  have hx : x ≠ 0 := fun h => (Complex.slitPlane_ne_zero he) (by simp [h])
  obtain ⟨F,hF⟩ := linear_quadratic_primitive_complex (j + k - 1) l hΔ hp (fun _ => pow_ne_zero _ hx)
  let M := (x / Complex.sqrt (e*x^2)) * ((f^2)^j * e^k / 2)
  have hxD : HasDerivAt (fun v => v^2) (2*x) x := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using (hasDerivAt_id x).fun_pow 2
  have hg := (hF.comp (h := fun v : ℂ => v^2) x hxD).const_mul M
  refine ⟨_, hg.congr_deriv ?_⟩
  have hr : Complex.sqrt (e*x^2) ≠ 0 := fun h => (Complex.slitPlane_ne_zero he)
    (by rw [← complex_sqrt_sq (e*x^2), h, zero_pow two_ne_zero])
  have hs : Complex.sqrt (a + b*(x^2) + c*(x^2)^2) ≠ 0 := fun h => (Complex.slitPlane_ne_zero hp)
    (by rw [← complex_sqrt_sq (a + b*(x^2) + c*(x^2)^2), h, zero_pow two_ne_zero])
  rw [mul_zpow f, mul_zpow e, zpow_mul f, zpow_mul x,
    zpow_sub₀ (pow_ne_zero _ hx), zpow_add₀ (pow_ne_zero _ hx), zpow_one]
  simp only [M, zpow_ofNat]
  field_simp [hx, hr, hs]

/-- Work problem 38782 on every regular real single-conic chart. -/
theorem work38782_real {a b c d e x : ℝ} (hp : 0 < d + e*x^2)
    (hT : a + b*x^2 + c*x^4 ≠ 0) :
    ∃ F : ℝ → ℝ, HasDerivAt F (x^10 / (Real.sqrt (d + e*x^2) * (a + b*x^2 + c*x^4)^2)) x := by
  obtain ⟨F,hF⟩ := single_conic_primitive_real (a := a) (b := b) (c := c) (f := 1) 10 (-2) 0
    hp (by omega) (fun _ => hT)
  refine ⟨F,hF.congr_deriv ?_⟩
  rw [one_mul, Real.rpow_intCast, Real.rpow_intCast, zpow_ofNat]
  rw [Int.cast_zero, zero_sub, Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
  simp only [zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_inv_rev]
  ring

end OSR.RubiExtension.Trinomials.ConicHandoff
