module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.ProofsRules017To018OfBinomialByRewriting
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules017To018WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 7.5.2: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor.heads
    rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_real_with_heads.off_all_cuts_real

theorem rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor.heads
    rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_off_all_cuts

theorem rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor.heads
    rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_real_with_heads.off_all_cuts_real

theorem rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor.heads
    rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_off_all_cuts

end OSR.Rubi
