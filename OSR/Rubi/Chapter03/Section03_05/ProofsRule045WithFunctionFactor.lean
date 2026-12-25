module

public import OSR.Rubi.Chapter03.Section03_05.ProofsRules027To045
public import OSR.Rubi.Chapter03.Section03_05.StatedRule045WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 3.5: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor.heads
    rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_real)

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor.heads
    rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsForAllExponentsWithHeads_complex_of_holds_f (by decide) rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_complex)

end OSR.Rubi
