module

public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRule025WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 4.1.2.3: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion.heads
    rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion.heads
    rubi04_01_02_03Rule025SinPowerTimesTwoPowersOfLinearInSinUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
