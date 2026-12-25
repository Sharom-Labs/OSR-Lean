module

public import OSR.Rubi.Chapter01.Section01_03_01.StatedRule014WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion

@[expose] public section

/-!
# Rubi section 1.3.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected.heads
    rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected.heads
    rubi01_03_01Rule014LinearPowerTimesCubicPowerUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_coefficient_expansion {} (by decide)

end OSR.Rubi
