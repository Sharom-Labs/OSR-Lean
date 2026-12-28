module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01Version4_16.ProofsVersion4_16Rule027FunctionTimesTrinomialPowerRewriting
public import OSR.Rubi.Chapter09.Section09_01Version4_16.ProofsVersion4_16Rules009To027ByRewriting
public import OSR.Rubi.Chapter09.Section09_01Version4_16.StatedVersion4_16Rules026To027WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 9.1: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor.heads
    rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor.heads rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting_holds_off_all_cuts)

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor.heads
    rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor.heads rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts)

end OSR.Rubi
