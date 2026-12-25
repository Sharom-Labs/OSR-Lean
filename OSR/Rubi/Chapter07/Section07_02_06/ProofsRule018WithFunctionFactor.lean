module

public import OSR.Rubi.Chapter07.Section07_02_06.ProofsRules001To018BySubstitution
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRule018WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 7.2.6: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor.heads
    rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_real)

theorem rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor.heads
    rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi07_02_06Rule018FunctionTimesPowerOfArcsechOfBinomialRewriting_holds_complex)

end OSR.Rubi
