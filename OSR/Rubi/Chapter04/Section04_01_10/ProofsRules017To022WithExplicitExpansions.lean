module

public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules017To022WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
public import OSR.Toolkit.PowersAsMultipleAngleSums

@[expose] public section

/-!
# Rubi section 4.1.10: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected.heads
    rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_binomial_expansion {}

theorem rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected.heads
    rubi04_01_10Rule022LinearPowerTimesPowerOfLinearInSinUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_binomial_expansion {}

theorem rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected.heads
    rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_multiple_angle_sum
    (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) {}

theorem rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected.heads
    rubi04_01_10Rule017LinearPowerTimesSinPowerUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) {}

end OSR.Rubi
