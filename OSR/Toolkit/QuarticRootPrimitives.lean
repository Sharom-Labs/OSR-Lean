module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Differentiating a numerator divided by the square root of a quartic -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower

/-- The quotient rule in a form with the original power `u^(3/2)` in the denominator. -/
theorem InterpretationLaws.hasDerivAt_div_scaled_root_of_three_halves
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {f u : 𝕜 → 𝕜} {f' u' t k : 𝕜} (hf : HasDerivAt f f' t) (hu : HasDerivAt u u' t)
    (hp : P.powDefined (u t) (3 * 2⁻¹)) (hk : k ≠ 0) :
    HasDerivAt (fun v => f v * (k * I.root (u v) 2)⁻¹)
      ((f' * u t - f t * (2⁻¹ * u')) * k⁻¹ * (P.pow (u t) (3 * 2⁻¹))⁻¹) t := by
  obtain ⟨hr, hu0, he⟩ := L.pow_three_halves hp
  have hr0 := L.root_ne_zero hr hu0
  have hd := (L.hasDerivAt_root_comp hu hr hu0).1.const_mul k
  refine (hf.fun_mul (hd.fun_inv (mul_ne_zero hk hr0))).congr_deriv ?_
  rw [he]
  generalize f t = F
  generalize u t = U at hu0 ⊢
  generalize I.root (u t) 2 = R at hr0 ⊢
  field_simp
  ring

end OSR.Toolkit
