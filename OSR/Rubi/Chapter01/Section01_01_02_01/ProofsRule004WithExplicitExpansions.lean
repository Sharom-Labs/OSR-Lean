module

public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRule004WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion

@[expose] public section

/-!
# Rubi section 1.1.2.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected.heads
    rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_binomial_expansion {}

theorem rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected.heads
    rubi01_01_02_01Rule004QuadraticBinomialPowerUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
