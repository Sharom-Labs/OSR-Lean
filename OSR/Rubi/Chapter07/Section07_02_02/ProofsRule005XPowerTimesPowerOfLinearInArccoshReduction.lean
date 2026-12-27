module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_02.StatedRules001To007
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_02_02.ProofsRule005WithXPower
import OSR.Toolkit.NonzeroLinears

@[expose] public section

/-!
# A rule of section 7.2.2 over ℂ

The reduction holds wherever the integrand is defined, also over ℂ.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (h1 : InverseFunctionDerivativeLaws I) (h2 : ArccoshDerivativeLaws I) (h3 : StrictOrderLaws I)
    (h4 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction.conditions
      rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction.result
      rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction.integrals := fun env h =>
  rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws I P K h1 h2 h3 h4 env (by
    simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    have n1 := (h4.1 _ h.2.2.1).2.1
    simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    tauto)

theorem rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction_holds_complex : rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws _ _ PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex ArccoshDerivativeLaws.complex StrictOrderLaws.complex
    complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end OSR.Rubi
