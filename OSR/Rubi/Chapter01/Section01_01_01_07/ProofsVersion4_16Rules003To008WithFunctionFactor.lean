module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedVersion4_16Rules003To008WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_07.ProofsVersion4_16Rules003To004OfFunctionAndXPowerAndPowerOfXPowerSumByRewriting
import OSR.Rubi.Chapter01.Section01_01_01_07.ProofsVersion4_16Rules007To011ByRewriting
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Rubi section 1.1.1.7: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts)

theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_off_all_cuts)

theorem rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_off_all_cuts)

theorem rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_real.off_all_cuts_real)

theorem rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_off_all_cuts)

end OSR.Rubi
