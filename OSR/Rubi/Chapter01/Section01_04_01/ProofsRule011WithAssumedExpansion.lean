module

public import OSR.Rubi.Chapter01.Section01_04_01.StatedRule011WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 1.4.1: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion.heads
    rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion.heads
    rubi01_04_01Rule011XPowerTimesFunctionUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
