module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRule024WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.2.1.5: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected.heads
    rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected.heads
    rubi01_02_01_05Rule024TwoQuadraticPowersTimesLinearUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_coefficient_expansion {} (by decide)

end OSR.Rubi
