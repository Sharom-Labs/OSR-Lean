module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRule018WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.4.3: functions of `x` that RUBI writes differently

All of these rules follow from one theorem (`OSR.Toolkit.RewrittenFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables.heads rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables.heads rubi01_04_03Rule018PowerOfBinomialInSumOfXAndSqrtQuadraticUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
