module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRule021WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 3.2.3: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables.heads
    rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables.heads
    rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
