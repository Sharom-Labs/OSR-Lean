module

public import OSR.Rubi.Chapter03.Section03_01_03.StatedRule022WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions

@[expose] public section

/-!
# Rubi section 3.1.3: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables.heads
    rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables .real :=
  holdsForAllExponentsWithHeads_real_of_function_rewriting {}

theorem rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables.heads
    rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables .complex :=
  holdsForAllExponentsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
