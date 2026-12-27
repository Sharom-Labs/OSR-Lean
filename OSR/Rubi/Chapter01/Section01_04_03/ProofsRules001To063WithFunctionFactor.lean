module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules001To027ByExpansion
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules054To063OfSumOfXPowerAndSqrtBinomial
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.4.3: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor.heads
    rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_holds_real.off_all_cuts_real

theorem rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor.heads
    rubi01_04_03Rule001FunctionOverSqrtLinearExpansionFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_04_03Rule001FunctionOverSqrtLinearExpansion_holds_off_all_cuts

theorem rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor.heads
    rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_04_03Rule002FunctionOverSqrtLinearExpansion_holds_real.off_all_cuts_real)

theorem rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor.heads
    rubi01_04_03Rule002FunctionOverSqrtLinearExpansionFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_04_03Rule002FunctionOverSqrtLinearExpansion_holds_off_all_cuts)

theorem rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor.heads
    rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_holds_real.off_all_cuts_real

theorem rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor.heads
    rubi01_04_03Rule003FunctionOverSqrtLinearExpansionFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_04_03Rule003FunctionOverSqrtLinearExpansion_holds_off_all_cuts

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor.heads rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate_holds_real.off_all_cuts_real)

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor.heads rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerateFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate_holds_off_all_cuts)

theorem rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor.heads
    rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_holds_real.off_all_cuts_real

theorem rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor.heads
    rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansionFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_04_03Rule063FunctionOverSumOfXPowerAndSqrtBinomialExpansion_holds_off_all_cuts

end OSR.Rubi
