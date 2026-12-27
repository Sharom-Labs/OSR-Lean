module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_10.StatedRule011WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.5.10: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected.heads
    rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected.heads
    rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
