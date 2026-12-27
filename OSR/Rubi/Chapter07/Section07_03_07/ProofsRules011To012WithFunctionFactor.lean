module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules011To012WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRules009To012OfArctanhOfExpAndArccothOfBinomial
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 7.3.7: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor.heads
    rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_real.off_all_cuts_real)

theorem rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor.heads
    rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_off_all_cuts)

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor.heads
    rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_real.off_all_cuts_real)

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor.heads
    rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_off_all_cuts)

end OSR.Rubi
