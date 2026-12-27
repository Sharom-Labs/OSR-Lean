module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01Version4_16.StatedVersion4_16Rule002WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.3.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected.heads
    rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_polynomial_function_expansion {}

theorem rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected.heads
    rubi01_03_01Version4_16Rule002PolynomialPowerUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_polynomial_function_expansion {}

end OSR.Rubi
