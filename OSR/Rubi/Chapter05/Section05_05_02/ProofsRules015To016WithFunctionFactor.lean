module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_02.ProofsRules015To016OfBinomialByRewriting
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules015To016WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 5.5.2: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor.heads
    rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_real_with_heads.off_all_cuts_real

theorem rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor.heads
    rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_off_all_cuts

theorem rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor.heads
    rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_real_with_heads.off_all_cuts_real

theorem rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor.heads
    rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_off_all_cuts

end OSR.Rubi
