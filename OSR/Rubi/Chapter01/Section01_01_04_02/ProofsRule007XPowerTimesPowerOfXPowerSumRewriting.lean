module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_02.StatedRules005To019
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantFactor

@[expose] public section

/-!
# Rubi section 1.1.4.2: rules with a locally constant factor
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "c" "m" "k" [] (by decide) (by decide) (.of_succ_div_int L "n" (by decide))

theorem rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.heads rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ =>
    rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.heads rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ =>
    rubi01_01_04_02Rule007XPowerTimesPowerOfXPowerSumRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
