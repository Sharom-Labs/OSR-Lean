module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.ProofsRules001To015Part2
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRule001WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 3.2.3: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor.heads
    rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_real.off_all_cuts_real)

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor.heads
    rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_off_all_cuts)

end OSR.Rubi
