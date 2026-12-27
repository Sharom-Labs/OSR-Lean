module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_03.StatedRule002WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.3.1.3: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluatedCorrected.heads
    rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluatedCorrected.heads
    rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
