module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.ProofsLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRule021WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.3.3: the factor `Fx` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_03Rule021PowerOfXPowerSumRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule021PowerOfXPowerSumRewritingFunctionFactor.heads
    rubi01_03_03Rule021PowerOfXPowerSumRewritingFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "Fx") (by decide) {} rubi01_03_03Rule021PowerOfXPowerSumRewriting_holds_off_all_cuts

end OSR.Rubi
