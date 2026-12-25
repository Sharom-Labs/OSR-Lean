module

public import OSR.Rubi.Chapter07.Section07_01_03.StatedRule014WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 7.1.3: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion.heads
    rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion.heads
    rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
