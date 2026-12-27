module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRule001WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.2.5: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_02_05Rule001ThreeQuadraticBinomialPowersUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_coefficient_expansion {} (by decide)

end OSR.Rubi
