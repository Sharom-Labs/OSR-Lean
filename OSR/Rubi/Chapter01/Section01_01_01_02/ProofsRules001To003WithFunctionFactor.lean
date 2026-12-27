module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To003WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsLocallyConstantFactor
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRule002FunctionTimesTwoLinearPowersRewriting
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules001To005WithPowersOfLinear
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 1.1.1.2: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads
    rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads
    rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_off_all_cuts)

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor.heads rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_real.off_all_cuts_real)

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor.heads rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_off_all_cuts)

theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads
    rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_real.off_all_cuts_real

theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads
    rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_off_all_cuts

end OSR.Rubi
