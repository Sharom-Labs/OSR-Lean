module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRule022WithExplicitExpansions
public import OSR.Toolkit.PowersAsBinomialSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 3.5: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected.heads
    rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected.heads
    rubi03_05Rule022PowerOfLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

end OSR.Rubi
