module

public import OSR.Rubi.Chapter04.Section04_03_10.StatedRule007WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion

@[expose] public section

/-!
# Rubi section 4.3.10: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected.heads
    rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_binomial_expansion {}

theorem rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected.heads
    rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
