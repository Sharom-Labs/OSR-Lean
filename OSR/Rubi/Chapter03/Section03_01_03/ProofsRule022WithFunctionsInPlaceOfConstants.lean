module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRule022WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 3.1.3: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables.heads
    rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables.heads
    rubi03_01_03Rule022BinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
