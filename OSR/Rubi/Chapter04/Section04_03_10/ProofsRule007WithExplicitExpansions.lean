module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRule007WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.3.10: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected.heads
    rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected.heads
    rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
