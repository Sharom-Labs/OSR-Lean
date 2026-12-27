module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRule005WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.5.1.2: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_01_02Rule005PowerOfLinearInCscTimesCscPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule005PowerOfLinearInCscTimesCscPowerUnevaluatedCorrected.heads
    rubi04_05_01_02Rule005PowerOfLinearInCscTimesCscPowerUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi04_05_01_02Rule005PowerOfLinearInCscTimesCscPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule005PowerOfLinearInCscTimesCscPowerUnevaluatedCorrected.heads
    rubi04_05_01_02Rule005PowerOfLinearInCscTimesCscPowerUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
