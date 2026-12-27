module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules012To044WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
public import OSR.Toolkit.PowersAsBinomialSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.3.2: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected.heads
    rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_polynomial_division {} (by decide)

theorem rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected.heads
    rubi01_01_03_02Rule044XPowerOverBinomialUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_polynomial_division {} (by decide)

theorem rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected.heads
    rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected.heads
    rubi01_01_03_02Rule012XPowerTimesBinomialPowerUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

end OSR.Rubi
