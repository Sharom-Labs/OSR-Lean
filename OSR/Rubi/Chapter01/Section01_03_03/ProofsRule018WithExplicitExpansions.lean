module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRule018WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.3.3: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluatedCorrected.heads
    rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_polynomial_function_expansion {}

theorem rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluatedCorrected.heads
    rubi01_03_03Rule018FunctionTimesPolynomialPowerUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_polynomial_function_expansion {}

end OSR.Rubi
