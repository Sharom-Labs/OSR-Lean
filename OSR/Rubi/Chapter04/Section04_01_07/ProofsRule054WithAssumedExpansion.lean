module

public import OSR.Rubi.Chapter04.Section04_01_07.StatedRule054WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 4.1.7: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluatedAssumedExpansion.heads
    rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluatedAssumedExpansion.heads
    rubi04_01_07Rule054SinPowerTimesPowerOfBinomialInSinUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
