module

public import OSR.Rubi.Chapter07.Section07_02_03.StatedRule023WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 7.2.3: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingAssumedExpansion.heads
    rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingAssumedExpansion.heads
    rubi07_02_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArccoshRewritingAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
