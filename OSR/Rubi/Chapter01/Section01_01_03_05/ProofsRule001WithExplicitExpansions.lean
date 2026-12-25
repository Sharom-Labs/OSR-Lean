module

public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRule001WithExplicitExpansions
public import OSR.Toolkit.PowersAsBinomialSums

@[expose] public section

/-!
# Rubi section 1.1.3.5: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_binomialSum {}

theorem rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_binomialSum {}

end OSR.Rubi
