module

public import OSR.Rubi.Chapter06.Section06_07_07.StatedRule045WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 6.7.7: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion.heads
    rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion.heads
    rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
