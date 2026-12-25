module

public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules002To038WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
public import OSR.Toolkit.PowersAsBinomialSums

@[expose] public section

/-!
# Rubi section 1.1.3.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected.heads
    rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected.heads
    rubi01_01_03_01Rule002BinomialPowerUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_coefficient_expansion {} (by decide)

theorem rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected.heads
    rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_binomialSum {}

theorem rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected.heads
    rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_binomialSum {}

end OSR.Rubi
