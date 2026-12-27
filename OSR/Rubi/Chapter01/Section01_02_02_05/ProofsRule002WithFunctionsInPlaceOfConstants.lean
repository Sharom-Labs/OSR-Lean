module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_05.StatedRule002WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.2.2.5: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_05Rule002XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule002XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluatedFunctionVariables.heads
    rubi01_02_02_05Rule002XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi01_02_02_05Rule002XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule002XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluatedFunctionVariables.heads
    rubi01_02_02_05Rule002XPowerTimesPolynomialTimesQuarticTrinomialPowerUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
