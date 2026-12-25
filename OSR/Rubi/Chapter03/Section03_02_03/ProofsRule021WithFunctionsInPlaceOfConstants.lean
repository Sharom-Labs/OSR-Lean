module

public import OSR.Rubi.Chapter03.Section03_02_03.StatedRule021WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions

@[expose] public section

/-!
# Rubi section 3.2.3: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables.heads
    rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables .real :=
  holdsForAllExponentsWithHeads_real_of_function_rewriting {}

theorem rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables.heads
    rubi03_02_03Rule021FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersUnevaluatedFunctionVariables .complex :=
  holdsForAllExponentsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
