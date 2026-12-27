module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRule018WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 6.7.6: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables.heads
    rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables.heads
    rubi06_07_06Rule018LinearPowerTimesTwoPowersOfFunctionOfLinearUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
