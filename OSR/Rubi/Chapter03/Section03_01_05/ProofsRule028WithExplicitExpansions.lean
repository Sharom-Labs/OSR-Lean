module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRule028WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 3.1.5: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected.heads
    rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_polynomial_function_expansion {}

theorem rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected.heads
    rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_polynomial_function_expansion {}

end OSR.Rubi
