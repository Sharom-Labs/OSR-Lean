module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules005To015WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
public import OSR.Toolkit.PolynomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.2.2: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected.heads
    rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_polynomial_division {} (by decide)

theorem rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected.heads
    rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_polynomial_division {} (by decide)

theorem rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected.heads
    rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected.heads
    rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
