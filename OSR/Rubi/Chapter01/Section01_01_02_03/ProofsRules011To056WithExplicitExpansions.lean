module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules011To056WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
public import OSR.Toolkit.PolynomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.2.3: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_coefficient_expansion {} (by decide)

theorem rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
