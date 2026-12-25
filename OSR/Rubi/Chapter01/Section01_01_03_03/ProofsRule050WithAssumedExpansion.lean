module

public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRule050WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
# Rubi section 1.1.3.3: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_03Rule050TwoBinomialPowersUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule050TwoBinomialPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_03_03Rule050TwoBinomialPowersUnevaluatedAssumedExpansion .real :=
  holdsForAllExponentsWithHeads_real_of_assumed_expansion {}

theorem rubi01_01_03_03Rule050TwoBinomialPowersUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule050TwoBinomialPowersUnevaluatedAssumedExpansion.heads
    rubi01_01_03_03Rule050TwoBinomialPowersUnevaluatedAssumedExpansion .complex :=
  holdsForAllExponentsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
