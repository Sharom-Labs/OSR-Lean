module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.ProofsRules026To031
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules030To031WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 5.1.6: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor.heads
    rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_real.off_all_cuts_real)

theorem rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor.heads
    rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_off_all_cuts)

theorem rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor.heads
    rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_real.off_all_cuts_real)

theorem rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor.heads
    rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_off_all_cuts)

end OSR.Rubi
