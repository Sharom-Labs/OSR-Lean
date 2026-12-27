module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRule028WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 7.1.4: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion.heads
    rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion.heads
    rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
