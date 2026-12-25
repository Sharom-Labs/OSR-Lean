module

public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRule069WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions

@[expose] public section

/-!
# Rubi section 1.1.3.3: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables.heads
    rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables .real :=
  holdsForAllExponentsWithHeads_real_of_function_rewriting {}

theorem rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables.heads
    rubi01_01_03_03Rule069TwoFunctionPowersUnevaluatedFunctionVariables .complex :=
  holdsForAllExponentsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
