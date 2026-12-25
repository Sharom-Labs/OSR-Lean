module

public import OSR.Rubi.Chapter01.Section01_01_02_10.StatedRule001WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 1.1.2.10: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_10Rule001PolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_10Rule001PolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads
    rubi01_01_02_10Rule001PolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi01_01_02_10Rule001PolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_10Rule001PolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads
    rubi01_01_02_10Rule001PolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
