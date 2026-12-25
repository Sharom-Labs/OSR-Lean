module

public import OSR.Rubi.Chapter04.Section04_05_10.StatedRule011WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion

@[expose] public section

/-!
# Rubi section 4.5.10: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected.heads
    rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_binomial_expansion {}

theorem rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected.heads
    rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
