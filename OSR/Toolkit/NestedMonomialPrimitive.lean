module

public import OSR.FractionalPower.Toolkit

@[expose] public noncomputable section

/-! # Derivatives and primitives of unsplit nested monomial powers -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- Keep the nested power intact: its logarithmic derivative does not depend on the branch. -/
theorem hasDerivAt_nested_monomial_pow {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {t b m p : 𝕜} (hm : P.powDefined t m) (hp : P.powDefined (b * P.pow t m) p) :
    HasDerivAt (fun v => P.pow (b * P.pow v m) p) (m * p * P.pow (b * P.pow t m) p / t) t := by
  have hz := K.ne_zero _ _ hp
  have h := K.hasDerivAt_comp_div (f := fun v => b * P.pow v m) hp ((K.hasDerivAt_pow_div hm).const_mul b)
  refine h.congr_deriv ?_
  field_simp [left_ne_zero_of_mul hz, right_ne_zero_of_mul hz, K.ne_zero _ _ hm]

/-- A constant logarithmic slope gives a primitive without selecting a new power branch. -/
theorem hasDerivAt_monomial_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {W : 𝕜 → 𝕜} {t s : 𝕜} (ht : t ≠ 0) (hs : 1 + s ≠ 0)
    (hW : HasDerivAt W (s * W t / t) t) :
    HasDerivAt (fun v => v * W v * (1 + s)⁻¹) (W t) t := by
  refine (((hasDerivAt_id' t).fun_mul hW).mul_const _).congr_deriv ?_
  field_simp [ht, hs]

theorem hasDerivAt_weighted_nested_monomial_pow {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {t b m n p : 𝕜} (hm : P.powDefined t m) (hn : P.powDefined t n)
    (hp : P.powDefined (b * P.pow t n) p) :
    let W := fun v => P.pow v m * P.pow (b * P.pow v n) p
    HasDerivAt W ((m + n * p) * W t / t) t := by
  refine ((K.hasDerivAt_pow_div hm).fun_mul (hasDerivAt_nested_monomial_pow K hn hp)).congr_deriv ?_
  dsimp only
  ring

def weightedNestedMonomialDivisor : Expr :=
  .app2 .add (.int 1) (.app2 .add (.var "m") (.app2 .mul (.var "mn") (.var "p")))

end OSR.Toolkit
