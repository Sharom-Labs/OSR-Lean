module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules036To082WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.7.5: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion.heads
    rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion.heads
    rubi04_07_05Rule082FunctionUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

theorem rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion.heads
    rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion.heads
    rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
