module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_05_10.StatedRules001To002WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 6.5.10: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables.heads
    rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables.heads
    rubi06_05_10Rule001LinearPowerTimesSechPowerUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables.heads
    rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables.heads
    rubi06_05_10Rule002LinearPowerTimesCschPowerUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
