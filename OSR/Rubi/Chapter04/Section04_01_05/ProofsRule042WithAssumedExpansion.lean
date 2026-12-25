module

public import OSR.Rubi.Chapter04.Section04_01_05.StatedRule042WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 4.1.5: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion.heads
    rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion.heads
    rubi04_01_05Rule042CosPowerTimesSinPowerOverLinearInCosAndSinUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
