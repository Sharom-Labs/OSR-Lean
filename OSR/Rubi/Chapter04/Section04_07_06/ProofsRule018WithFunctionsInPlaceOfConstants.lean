module

public import OSR.Rubi.Chapter04.Section04_07_06.StatedRule018WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions

@[expose] public section

/-!
# Rubi section 4.7.6: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables.heads
    rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables .real :=
  holdsForAllExponentsWithHeads_real_of_function_rewriting {}

theorem rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables.heads
    rubi04_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables .complex :=
  holdsForAllExponentsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
