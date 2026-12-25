module

public import OSR.Rubi.Chapter07.Section07_01_06.ProofsRules001To013OfPowerOfLinearInArcsinhOfLinearBySubstitution
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRule013WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 7.1.6: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor.heads
    rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_real)

theorem rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor.heads
    rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_complex)

end OSR.Rubi
