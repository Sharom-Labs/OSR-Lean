module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRule007WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.2.8: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected.heads
    rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected.heads
    rubi01_01_02_08Rule007XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
