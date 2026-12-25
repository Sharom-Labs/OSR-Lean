module

public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule013AndVersion4_16Rule004WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion

@[expose] public section

/-!
# Rubi section 1.2.1.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected.heads
    rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected.heads
    rubi01_02_01_01Version4_16Rule004QuadraticPowerUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_coefficient_expansion {} (by decide)

theorem rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected.heads
    rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected.heads
    rubi01_02_01_01Rule013QuadraticPowerUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_coefficient_expansion {} (by decide)

end OSR.Rubi
