module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRule045WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_05.ProofsRules041To045ByRewriting
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 3.5: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor.heads
    rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_real.off_all_cuts_real)

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor.heads
    rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_off_all_cuts)

end OSR.Rubi
