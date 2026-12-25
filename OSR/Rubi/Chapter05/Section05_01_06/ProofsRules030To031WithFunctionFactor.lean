module

public import OSR.Rubi.Chapter05.Section05_01_06.ProofsRules026To031
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules030To031WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 5.1.6: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor.heads
    rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_real)

theorem rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor.heads
    rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_complex)

theorem rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor.heads
    rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_real)

theorem rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor.heads
    rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_complex)

end OSR.Rubi
