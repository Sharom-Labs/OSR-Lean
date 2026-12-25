module

public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRule043WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion

@[expose] public section

/-!
# Rubi section 4.5.2.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected.heads
    rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_binomial_expansion {}

theorem rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected.heads
    rubi04_05_02_01Rule043TwoPowersOfLinearInCscUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
