module

public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRule015WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 1.1.1.7: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_01_07Rule015PolynomialTimesFourLinearPowersUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
