module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.ProofsRules001To018BySubstitution
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRule018WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 7.2.6: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor.heads
    rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_real.off_all_cuts_real)

theorem rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor.heads
    rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_off_all_cuts)

end OSR.Rubi
