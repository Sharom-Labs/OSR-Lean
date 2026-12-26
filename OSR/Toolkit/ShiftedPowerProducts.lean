module

public import OSR.FractionalPower.Toolkit

@[expose] public section

/-! # Derivatives of products of shifted powers -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower

/-- Differentiate the product of two powers after shifting both exponents by one.
The factors of the derivative are the original powers and the polynomial
`(m + 1) f' g + (p + 1) g' f`. -/
theorem PowerDerivativeLaws.hasDerivAt_mul_shifted_powers
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {f g : 𝕜 → 𝕜} {f' g' t m p : 𝕜}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hm : P.powDefined (f t) m) (hp : P.powDefined (g t) p) :
    HasDerivAt (fun v => P.pow (f v) (m + 1) * P.pow (g v) (p + 1))
      (P.pow (f t) m * P.pow (g t) p * ((m + 1) * f' * g t + (p + 1) * g' * f t)) t := by
  have h₁ := K.hasDerivAt_comp (K.defined_add_one hm) hf
  have h₂ := K.hasDerivAt_comp (K.defined_add_one hp) hg
  refine (h₁.fun_mul h₂).congr_deriv ?_
  rw [add_sub_cancel_right, add_sub_cancel_right, K.pow_add_one _ (K.ne_zero _ _ hm),
    K.pow_add_one _ (K.ne_zero _ _ hp)]
  ring

end OSR.Toolkit
