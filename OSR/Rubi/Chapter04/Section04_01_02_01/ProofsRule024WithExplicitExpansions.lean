module

public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRule024WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion

@[expose] public section

/-!
# Rubi section 4.1.2.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluatedCorrected.heads
    rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_binomial_expansion {}

theorem rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluatedCorrected.heads
    rubi04_01_02_01Rule024PowerOfLinearInSinTimesSinPowerUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
