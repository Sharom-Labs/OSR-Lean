module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To004WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsLocallyConstantFactor
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules002To006OfTwoBinomialPowers
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules003To048
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 1.1.2.3: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads
    rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads
    rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_02_03Rule002FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts)

theorem rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor.heads rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients_holds_real.off_all_cuts_real)

theorem rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor.heads rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficientsFunctionFactor
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_02_03Rule003FunctionTimesTwoBinomialPowersRewritingAnyCoefficients_holds_off_all_cuts)

theorem rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads
    rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_holds_real.off_all_cuts_real

theorem rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor.heads
    rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_01_02_03Rule004FunctionTimesTwoBinomialPowersRewriting_holds_off_all_cuts

end OSR.Rubi
