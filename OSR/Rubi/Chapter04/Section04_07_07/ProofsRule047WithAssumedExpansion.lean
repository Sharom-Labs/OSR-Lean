module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRule047WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.7.7: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion.heads
    rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion.heads
    rubi04_07_07Rule047ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
