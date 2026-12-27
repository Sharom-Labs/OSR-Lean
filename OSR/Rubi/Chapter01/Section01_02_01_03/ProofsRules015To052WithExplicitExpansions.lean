module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules015To052WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.2.1.3: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected.heads
    rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected.heads
    rubi01_02_01_03Rule015TwoLinearPowersTimesQuadraticPowerUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_coefficient_expansion {} (by decide)

theorem rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected.heads
    rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected.heads
    rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_coefficient_expansion {} (by decide)

end OSR.Rubi
