module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.QuadraticRootQuotient
import OSR.Toolkit.QuarticRootFactors

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The product of the two linear factors with opposite signs of the discriminant root. -/
theorem quadratic_discriminant_factors {𝕜 : Type} [CommRing 𝕜] {a b c q : 𝕜}
    (hq : q ^ 2 = b ^ 2 + -1 * 4 * a * c) (x : 𝕜) :
    (b + -1 * q + 2 * c * x) * (b + q + 2 * c * x) = (4 * c) * (a + b * x + c * x ^ 2) := by
  linear_combination -hq

/-- The product using the same sign of the discriminant root in both factors. -/
theorem quadratic_same_discriminant_factor {𝕜 : Type} [CommRing 𝕜] {a b c q : 𝕜}
    (hq : q ^ 2 = b ^ 2 + -1 * 4 * a * c) (x : 𝕜) :
    (b + q + 2 * c * x) * (2 * a + (b + q) * x) = (2 * (b + q)) * (a + b * x + c * x ^ 2) := by
  linear_combination x * hq

/-- The ratio between the square roots of two absolute affine factors and the source root. -/
theorem sqrt_abs_affine_factors_div_sqrt_quadratic {a b c q x : ℝ} (hq : q ^ 2 = b ^ 2 + -1 * 4 * a * c)
    (hbq : b + q ≠ 0) (h : 0 < a + b * x + c * x ^ 2) :
    0 < |b + q + 2 * c * x| ∧ 0 < |2 * a + (b + q) * x| ∧
      √|b + q + 2 * c * x| * √|2 * a + (b + q) * x| * (√(a + b * x + c * x ^ 2))⁻¹ =
        √|2 * (b + q)| := by
  have fac := quadratic_same_discriminant_factor hq x
  have h0 := (Real.sqrt_pos.2 h).ne'
  have hK : √|b + q + 2 * c * x| * √|2 * a + (b + q) * x| =
      √|2 * (b + q)| * √(a + b * x + c * x ^ 2) := by
    rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul, fac, abs_mul, abs_of_pos h, Real.sqrt_mul (abs_nonneg _)]
  have n1 : a + b * x + c * x ^ 2 ≠ 0 := h.ne'
  have fac0 : (b + q + 2 * c * x) * (2 * a + (b + q) * x) ≠ 0 :=
    fun z => mul_ne_zero (mul_ne_zero two_ne_zero hbq) n1 (fac ▸ z)
  refine ⟨abs_pos.mpr (left_ne_zero_of_mul fac0), abs_pos.mpr (right_ne_zero_of_mul fac0), ?_⟩
  rw [hK, mul_assoc, mul_inv_cancel₀ h0, mul_one]

theorem hasNonzeroDerivativeNear_affine_of_slope_ne_zero {A B t : ℂ} (hB : B ≠ 0) :
    HasNonzeroDerivativeNear t (fun x => A + B * x) :=
  hasNonzeroDerivativeNear_of_hasDerivAt (fun v => ((hasDerivAt_id' v).const_mul B).const_add A)
    (.of_forall fun _ => by simpa only [mul_one] using hB)

/-- A quadratic root and the roots of its two affine factors give a locally constant ratio. -/
theorem InterpretationLaws.hasDerivAt_affine_roots_div_quadratic_root_eq_zero {E : HeadInterpretation ℂ}
    (L : InterpretationLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E))
    {a b c A B C D k t : ℂ} (hk : k ≠ 0)
    (h : ∀ x, (A + B * x) * (C + D * x) = k * (a + b * x + c * x ^ 2))
    (u : A + B * t ∈ Complex.slitPlane) (v : C + D * t ∈ Complex.slitPlane)
    (w : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a + b * t + c * t ^ 2) 2) :
    HasDerivAt (fun x => (FieldInterpretation.complex.withHeadInterpretation E).root (A + B * x) 2 *
      (FieldInterpretation.complex.withHeadInterpretation E).root (C + D * x) 2 *
      ((FieldInterpretation.complex.withHeadInterpretation E).root (a + b * x + c * x ^ 2) 2)⁻¹) 0 t := by
  have fac (x : ℂ) : a + b * x + c * x ^ 2 = k⁻¹ * ((A + B * x) * (C + D * x)) := by
    rw [h, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  have w0 : a + b * t + c * t ^ 2 ≠ 0 := by
    rw [fac]
    exact mul_ne_zero (inv_ne_zero hk) (mul_ne_zero (Complex.slitPlane_ne_zero u) (Complex.slitPlane_ne_zero v))
  exact L.hasDerivAt_root_product_div_root_eq_zero (inv_ne_zero hk)
    (((hasDerivAt_id' t).const_mul B).const_add A) (((hasDerivAt_id' t).const_mul D).const_add C)
    (hasDerivAt_quadratic_polynomial a b c t) ((complex_root_two_defined_iff E _).2 (.inl u))
    ((complex_root_two_defined_iff E _).2 (.inl v)) w w0 fac

/-- Where all powers have a value, `U^p V^p / W^p` is locally constant when `W = k (U V)`. -/
theorem InterpretationLaws.hasDerivAt_product_powers_div_power_eq_zero
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {U V W : 𝕜 → 𝕜} {u' v' p k t : 𝕜} (hk : k ≠ 0) (fac : ∀ x, W x = k * (U x * V x))
    (u : HasDerivAt U u' t) (v : HasDerivAt V v' t)
    (pU : P.powDefined (U t) p) (pV : P.powDefined (V t) p) (pW : P.powDefined (W t) p) :
    HasDerivAt (fun x => P.pow (U x) p * P.pow (V x) p * (P.pow (W x) p)⁻¹) 0 t := by
  have lu := HasLogarithmicDerivativeAt.of_deriv u (L.pow.ne_zero _ _ pU)
  have lv := HasLogarithmicDerivativeAt.of_deriv v (L.pow.ne_zero _ _ pV)
  have lw := ((HasLogarithmicDerivativeAt.const hk t).mul (lu.mul lv)).congr (.of_forall fac)
  exact (((lu.pow L pU).mul (lv.pow L pV)).mul (lw.pow L pW).inv).hasDerivAt_zero (by ring)

/-- Multiplying a base by a nonzero constant does not change its power's logarithmic derivative. -/
theorem InterpretationLaws.hasDerivAt_scaled_power_div_power_eq_zero
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {Q : 𝕜 → 𝕜} {q' k p t : 𝕜} (hk : k ≠ 0) (hq : HasDerivAt Q q' t)
    (hp : P.powDefined (Q t) p) (hkp : P.powDefined (k * Q t) p) :
    HasDerivAt (fun x => P.pow (k * Q x) p * (P.pow (Q x) p)⁻¹) 0 t := by
  have h := HasLogarithmicDerivativeAt.of_deriv hq (L.pow.ne_zero _ _ hp)
  have hs := (HasLogarithmicDerivativeAt.const hk t).mul h
  exact ((hs.pow L hkp).mul (h.pow L hp).inv).hasDerivAt_zero (by ring)

end OSR.Toolkit
