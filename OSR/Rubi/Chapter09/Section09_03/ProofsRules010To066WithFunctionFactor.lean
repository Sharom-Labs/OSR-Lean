module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.ProofsLocallyConstantFactor
public import OSR.Rubi.Chapter09.Section09_03.ProofsRule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewriting
public import OSR.Rubi.Chapter09.Section09_03.ProofsRules009To011OfPowerOfSqrtBinomialByRewriting
public import OSR.Rubi.Chapter09.Section09_03.ProofsRules044To065ByRewriting
public import OSR.Rubi.Chapter09.Section09_03.StatedRules010To066WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 9.3: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor.heads rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_real.off_all_cuts_real)

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor.heads rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_off_all_cuts)

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor.heads rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_real.off_all_cuts_real)

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor.heads rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_off_all_cuts)

theorem rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor.heads rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor.heads rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerateFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      rubi09_03Rule051FunctionOverSumOfXPowerAndSqrtOfXPowerRewritingNondegenerate_holds_off_all_cuts

theorem rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueFormFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueFormFunctionFactor.heads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueFormFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAbsoluteValueForm_holds_real.off_all_cuts_real

theorem rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCutsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCutsFunctionFactor.heads rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCutsFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor.heads
    rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi09_03Rule066FunctionTimesTrinomialPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor.heads
    rubi09_03Rule066FunctionTimesTrinomialPowerRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi09_03Rule066FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts)

end OSR.Rubi
