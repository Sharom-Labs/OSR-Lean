module

public import OSR.Rubi.Chapter03.Section03_01_03.StatedRule020WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 3.1.3: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion.heads
    rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion.heads
    rubi03_01_03Rule020BinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
