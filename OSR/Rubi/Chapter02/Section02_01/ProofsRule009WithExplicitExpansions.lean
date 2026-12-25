module

public import OSR.Rubi.Chapter02.Section02_01.StatedRule009WithExplicitExpansions
public import OSR.Toolkit.PowersAsBinomialSums

@[expose] public section

/-!
# Rubi section 2.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected.heads
    rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_binomialSum {}

theorem rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected.heads
    rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_binomialSum {}

end OSR.Rubi
