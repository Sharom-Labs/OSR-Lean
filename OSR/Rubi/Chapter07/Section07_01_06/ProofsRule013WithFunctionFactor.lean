module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.ProofsRules001To013OfPowerOfLinearInArcsinhOfLinearBySubstitution
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRule013WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 7.1.6: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor.heads
    rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_real.off_all_cuts_real)

theorem rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor.heads
    rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi07_01_06Rule013FunctionTimesPowerOfArccschOfBinomialRewriting_holds_off_all_cuts)

end OSR.Rubi
