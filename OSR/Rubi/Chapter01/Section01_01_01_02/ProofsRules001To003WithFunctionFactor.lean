module

public import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules001To029OfTwoLinearPowers
public import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRule002FunctionTimesTwoLinearPowersRewriting
public import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To003WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 1.1.1.2: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads
    rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_real)

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads
    rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_complex)

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor.heads rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_real)

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor.heads rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficientsFunctionFactor
    .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewritingAnyCoefficients_holds_complex)

theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads
    rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_real

theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor.heads
    rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting_holds_complex

end OSR.Rubi
