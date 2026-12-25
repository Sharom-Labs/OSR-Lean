module

public import OSR.Rubi.Chapter04.Section04_07_07.StatedRule047WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 4.7.7: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion.heads
    rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion.heads
    rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
