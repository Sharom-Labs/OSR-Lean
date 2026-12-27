module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRule038WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.7.7: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables.heads
    rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables.heads
    rubi04_07_07Rule038ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
