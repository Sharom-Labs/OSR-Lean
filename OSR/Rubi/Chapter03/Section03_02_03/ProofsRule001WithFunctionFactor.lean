module

public import OSR.Rubi.Chapter03.Section03_02_03.ProofsRules001To015Part2
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRule001WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 3.2.3: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor.heads
    rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_real)

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor.heads
    rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_complex)

end OSR.Rubi
