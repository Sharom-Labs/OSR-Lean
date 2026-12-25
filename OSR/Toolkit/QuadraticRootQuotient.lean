module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LogAbs
import OSR.Toolkit.PolynomialFactors
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# `w = (b + 2 c v)/(2 √(s c) √T)` for `T = a + b v + c v²` and `s = ±1`

`1 - s w² = (4 a c - b²)/(4 c T)` and `w' = s (1 - s w²) √(s c)/√T`, so `arctanh(w)` for `s = 1` and
`-arctan(w)` for `s = -1` have the derivative `√(s c)/√T`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology Polynomial

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem hasDerivAt_quadratic_polynomial (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  refine ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
  push_cast
  ring

theorem InverseFunctionDerivativeLaws.hasDerivAt_quadratic_root_quotient (ic : InverseFunctionDerivativeLaws I) {a b c s t : 𝕜} (hs : s ^ 2 = 1) (hc : c ≠ 0)
    (h1 : I.rootDefined (s * c) 2) (h2 : I.rootDefined (a + b * t + c * t ^ 2) 2)
    (hT : a + b * t + c * t ^ 2 ≠ 0) :
    1 - s * ((b + 2 * c * t) * (2 * I.root (s * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 =
        (4 * a * c - b ^ 2) * (4 * c * (a + b * t + c * t ^ 2))⁻¹ ∧
      HasDerivAt (fun v => (b + 2 * c * v) * (2 * I.root (s * c) 2 * I.root (a + b * v + c * v ^ 2) 2)⁻¹)
        (s * (1 - s * ((b + 2 * c * t) * (2 * I.root (s * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2) *
          (I.root (s * c) 2 * (I.root (a + b * t + c * t ^ 2) 2)⁻¹)) t := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have k1 := ic.root_sq _ h1
  have k2 := ic.root_sq _ h2
  have d2 := (ic.root _ h2 hT).comp t (hasDerivAt_quadratic_polynomial a b c t)
  have n1 : I.root (s * c) 2 ≠ 0 := fun h => mul_ne_zero hs0 hc (by rw [← k1, h]; ring)
  have n2 : I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := fun h => hT (by rw [← k2, h]; ring)
  have h3 : HasDerivAt (fun v => b + 2 * c * v) (2 * c) t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 * c)).const_add b
  have h4 := h3.fun_mul ((d2.const_mul (2 * I.root (s * c) 2)).fun_inv
    (mul_ne_zero (mul_ne_zero two_ne_zero n1) n2))
  simp only [Function.comp_apply] at h4
  generalize I.root (s * c) 2 = S at *
  generalize I.root (a + b * t + c * t ^ 2) 2 = R at *
  have e1 : 1 - s * ((b + 2 * c * t) * (2 * S * R)⁻¹) ^ 2 =
      (4 * a * c - b ^ 2) * (4 * c * (a + b * t + c * t ^ 2))⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_pow, mul_pow, mul_pow, k1, k2]
    field_simp
    ring
  refine ⟨e1, h4.congr_deriv ?_⟩
  field_simp
  linear_combination (-4 * R ^ 2 * s) * k1 + ((b + 2 * c * t) ^ 2 - 4 * c * R ^ 2) * hs

theorem complex_root_defined_of_power {E : HeadInterpretation ℂ} {u p : ℂ} (hp : ¬∃ k : ℤ, p = k)
    (h : (PowerExtension.complexWithHeads E).powDefined u p) : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined u 2 :=
  ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), h.elim Or.inl fun h => absurd h.2 hp⟩

theorem real_root_defined_of_power {E : HeadInterpretation ℝ} {u p : ℝ} (hp : ¬∃ k : ℤ, p = k)
    (h : (PowerExtension.realWithHeads E).powDefined u p) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 :=
  ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), h.elim le_of_lt fun h => absurd h.2 hp⟩

/-- `T^(p + 1/2) = T^p √T`. -/
theorem InterpretationLaws.pow_add_half (L : InterpretationLaws I P) {u p : 𝕜} (h : P.powDefined u p) (hr : I.rootDefined u 2) :
    P.powDefined u (p + 1 * 2⁻¹) ∧ P.pow u (p + 1 * 2⁻¹) = P.pow u p * I.root u 2 ∧ I.root u 2 ≠ 0 := by
  have h0 := L.pow.ne_zero _ _ h
  have h1 := L.root_pow u 2⁻¹ hr h0
  obtain ⟨h2, h3⟩ := L.alg.add u p 2⁻¹ h h1
  rw [one_mul]
  exact ⟨h2, by rw [h3, L.pow_half u h0], fun h => h0 (by rw [← L.root_sq u hr, h]; ring)⟩

/-- `1 - z²` is off the negative axis only if `1 + z` and `1 - z` are. -/
theorem arctanh_defined_of_one_sub_sq {E : HeadInterpretation ℂ} {z : ℂ} (h : 1 - z ^ 2 ∈ Complex.slitPlane) :
    (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh z := by
  have key : ∀ w : ℂ, 1 - w ^ 2 ∈ Complex.slitPlane → 1 - w ∈ Complex.slitPlane := fun w hw => by
    by_contra hn
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
    obtain ⟨r, hr⟩ : ∃ r : ℝ, 1 - w = r := ⟨_, Complex.ext rfl (by rw [hn.2, Complex.ofReal_im])⟩
    rw [hr, Complex.ofReal_re] at hn
    have h2 : 1 - w ^ 2 = ((r * (2 - r) : ℝ) : ℂ) := by
      push_cast
      rw [← hr]
      ring
    rw [h2, Complex.ofReal_mem_slitPlane] at hw
    nlinarith [hn.1]
  exact ⟨by simpa using key (-z) (by simpa using h), key z h⟩

/-- `½ ln|(1 + w)/(1 - w)|` over ℝ has the derivative of `arctanh`. -/
theorem hasDerivAt_half_ln_abs_one_add_div_one_sub {E : HeadInterpretation ℝ} {w : ℝ} (h : 1 - w ^ 2 ≠ 0) :
    HasDerivAt (fun w => 2⁻¹ * (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs ((1 + w) * (1 + -1 * w)⁻¹)))
      (1 - w ^ 2)⁻¹ w := by
  simp only [ln_abs_real]
  have h1 : 1 + w ≠ 0 := fun e => h (by linear_combination (1 - w) * e)
  have h2 : 1 + -1 * w ≠ 0 := fun e => h (by linear_combination (1 + w) * e)
  have d1 : HasDerivAt (fun w : ℝ => 1 + w) 1 w := (hasDerivAt_id' w).const_add 1
  have d2 : HasDerivAt (fun w : ℝ => 1 + -1 * w) (-1) w := by
    simpa using ((hasDerivAt_id' w).const_mul (-1)).const_add 1
  refine (((d1.fun_mul (d2.fun_inv h2)).log (mul_ne_zero h1 (inv_ne_zero h2))).const_mul 2⁻¹).congr_deriv ?_
  rw [show 1 - w ^ 2 = (1 + w) * (1 + -1 * w) by ring]
  field_simp
  ring

/-- `1 - s w²` varies where `√T` is off its cut. -/
theorem hasNonzeroDerivativeNear_quadratic_root_quotient {E : HeadInterpretation ℂ} {a b c s t : ℂ} (hs : s ^ 2 = 1) (hc : c ≠ 0)
    (hk : 4 * a * c - b ^ 2 ≠ 0) (h1 : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (s * c) 2)
    (h2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a + b * v + c * v ^ 2) 2 ∧ a + b * v + c * v ^ 2 ≠ 0) :
    HasNonzeroDerivativeNear t fun v => 1 - s * ((b + 2 * c * v) * (2 * (FieldInterpretation.complex.withHeadInterpretation E).root (s * c) 2 *
      (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * v + c * v ^ 2) 2)⁻¹) ^ 2 := by
  have hq : HasNonzeroDerivativeNear t fun v => a + b * v + c * v ^ 2 :=
    (hasNonzeroDerivativeNear_polynomial (p := C c * X ^ 2 + C b * X + C a) (by rw [natDegree_quadratic hc]; decide) t).congr
      fun v => by simp; ring
  obtain ⟨q', hq⟩ := hq
  refine ⟨fun v => (4 * a * c - b ^ 2) * (4 * c)⁻¹ * (-q' v * ((a + b * v + c * v ^ 2) ^ 2)⁻¹), ?_⟩
  filter_upwards [hq, nhdsWithin_le_nhds h2.eventually_nhds] with v hv hw
  have h0 := hw.self_of_nhds.2
  have k : 4 * c ≠ 0 := mul_ne_zero (by norm_num) hc
  refine ⟨(((hv.1.fun_inv h0).const_mul ((4 * a * c - b ^ 2) * (4 * c)⁻¹)).congr_deriv (by ring)).congr_of_eventuallyEq
      (hw.mono fun y hy => ?_), mul_ne_zero (mul_ne_zero hk (inv_ne_zero k))
        (mul_ne_zero (neg_ne_zero.2 hv.2) (inv_ne_zero (pow_ne_zero 2 h0)))⟩
  beta_reduce
  rw [(InverseFunctionDerivativeLaws.hasDerivAt_quadratic_root_quotient (InverseFunctionDerivativeLaws.complex_with_heads E) hs hc h1 hy.1 hy.2).1, mul_inv (4 * c), ← mul_assoc]

end OSR.Toolkit
