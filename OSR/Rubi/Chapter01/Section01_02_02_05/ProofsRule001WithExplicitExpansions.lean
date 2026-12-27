module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_05.StatedRule001WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.2.2.5: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected.heads
    rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_polynomial_function_expansion {}

theorem rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected.heads
    rubi01_02_02_05Rule001PolynomialTimesQuarticTrinomialPowerUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_polynomial_function_expansion {}

end OSR.Rubi
