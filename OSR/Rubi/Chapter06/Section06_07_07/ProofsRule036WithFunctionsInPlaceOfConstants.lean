module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRule036WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 6.7.7: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables.heads
    rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables.heads
    rubi06_07_07Rule036ExpTimesPowerOfFunctionOfLinearUnevaluatedFunctionVariables .complex :=
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
