module

public import OSR.Rubi.Chapter01.Section01_01_01_06.StatedRule004WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 1.1.1.6: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_01_06Rule004PolynomialTimesThreeLinearPowersUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
