module

public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRule043WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 4.5.2.2: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_02_02Rule043CscPowerTimesTwoPowersOfLinearInCscUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule043CscPowerTimesTwoPowersOfLinearInCscUnevaluatedAssumedExpansion.heads
    rubi04_05_02_02Rule043CscPowerTimesTwoPowersOfLinearInCscUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi04_05_02_02Rule043CscPowerTimesTwoPowersOfLinearInCscUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule043CscPowerTimesTwoPowersOfLinearInCscUnevaluatedAssumedExpansion.heads
    rubi04_05_02_02Rule043CscPowerTimesTwoPowersOfLinearInCscUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
