module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.ProofsRules002To027
public import OSR.Rubi.Chapter07.Section07_05_02.ProofsRules021To032ByExpansion
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules022To028WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.ArbitraryFunctions
public import OSR.Toolkit.WithoutHeads
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 7.5.2: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables.heads
    rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["u"]) (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting_holds_real.off_all_cuts_real)

theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables.heads
    rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["u"]) (by decide) {} rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting_holds_off_all_cuts

theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables.heads
    rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["u"]) (by decide) {} rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting_holds_real_with_heads.off_all_cuts_real

theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables.heads
    rubi07_05_02Rule023ExpOfArccschOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["u"]) (by decide) {} rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting_holds_off_all_cuts

theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables.heads
    rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["u"]) (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting_holds_real.off_all_cuts_real)

theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables.heads
    rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["u"]) (by decide) {} rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting_holds_off_all_cuts

theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables.heads
    rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_rule (us := ["u"]) (by decide) {} rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting_holds_real_with_heads.off_all_cuts_real

theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables.heads
    rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_rule (us := ["u"]) (by decide) {} rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting_holds_off_all_cuts

end OSR.Rubi
