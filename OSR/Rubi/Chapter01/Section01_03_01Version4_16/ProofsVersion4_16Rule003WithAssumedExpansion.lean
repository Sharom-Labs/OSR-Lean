module

public import OSR.Rubi.Chapter01.Section01_03_01Version4_16.StatedVersion4_16Rule003WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 1.3.1: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion.heads
    rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion.heads
    rubi01_03_01Version4_16Rule003PolynomialPowerUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
