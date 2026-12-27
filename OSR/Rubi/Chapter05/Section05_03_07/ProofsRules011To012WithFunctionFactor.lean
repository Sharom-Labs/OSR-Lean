module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules011To012WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules005To012OfArctanOrArccotOfBinomial
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 5.3.7: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor.heads
    rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting_holds_real.off_all_cuts_real)

theorem rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor.heads
    rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_03_07Rule011FunctionTimesPowerOfArccotOfBinomialRewriting_holds_off_all_cuts)

theorem rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor.heads
    rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_real.off_all_cuts_real)

theorem rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor.heads
    rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting_holds_off_all_cuts)

end OSR.Rubi
