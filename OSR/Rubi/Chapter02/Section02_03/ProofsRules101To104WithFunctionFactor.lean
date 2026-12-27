module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.ProofsRules078To102
public import OSR.Rubi.Chapter02.Section02_03.ProofsLocallyConstantFactor
public import OSR.Rubi.Chapter02.Section02_03.StatedRules101To104WithFunctionFactor
public import OSR.Toolkit.ArbitraryFactor
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 2.3: the factor `u` is any function of `x`

The theorems for a constant factor give these ones (`OSR.Toolkit.ArbitraryFactor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor.heads
    rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi02_03Rule101FunctionTimesExpPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor.heads
    rubi02_03Rule101FunctionTimesExpPowerRewritingFunctionFactor .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1", "w0", "w1"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi02_03Rule101FunctionTimesExpPowerRewriting_holds_off_all_cuts)

theorem rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor.heads
    rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi02_03Rule102FunctionTimesExpPowerRewriting_holds_real.off_all_cuts_real)

theorem rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor.heads
    rubi02_03Rule102FunctionTimesExpPowerRewritingFunctionFactor .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F", "G"] ["v0", "v1", "w0", "w1"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi02_03Rule102FunctionTimesExpPowerRewriting_holds_off_all_cuts)

theorem rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor.heads
    rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_real.off_all_cuts_real

theorem rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor.heads
    rubi02_03Rule103FunctionTimesExpPowerRewritingFunctionFactor .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1", "w0", "w1"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi02_03Rule103FunctionTimesExpPowerRewriting_holds_off_all_cuts

theorem rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor.heads
    rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {} rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_real.off_all_cuts_real

theorem rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor.heads
    rubi02_03Rule104FunctionTimesExpPowerRewritingFunctionFactor .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F", "G"] ["v0", "v1", "w0", "w1"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {} rubi02_03Rule104FunctionTimesExpPowerRewriting_holds_off_all_cuts

end OSR.Rubi
