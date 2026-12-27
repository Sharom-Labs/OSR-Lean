module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRule045WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 6.7.7: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion.heads
    rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion.heads
    rubi06_07_07Rule045ExpTimesTwoPowersOfFunctionOfLinearRewritingAssumedExpansion .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
