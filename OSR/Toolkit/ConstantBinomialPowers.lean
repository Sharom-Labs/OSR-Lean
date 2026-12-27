module

public import OSR.FractionalPower.Toolkit

@[expose] public noncomputable section

/-! # Constant binomial powers and their zero derivative -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

def constantBinomialPowerCondition (s k p : String) : Condition :=
  .eq (.app2 .mul (.app2 .mul (.var s) (.var k)) (.var p)) (.int 0)

theorem constant_binomial_power_derivative {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) {t d e n p : 𝕜}
    (h : (e = 0 ∨ n = 0) ∨ p = 0) (hn : P.powDefined t n) (hp : P.powDefined (d + e * P.pow t n) p) :
    HasDerivAt (fun v => P.pow (d + e * P.pow v n) p) 0 t := by
  have hU := ((K.hasDerivAt_pow_div hn).const_mul e).const_add d
  refine (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v n) hp hU).congr_deriv ?_
  rcases h with (rfl | rfl) | rfl <;> simp

end OSR.Toolkit
