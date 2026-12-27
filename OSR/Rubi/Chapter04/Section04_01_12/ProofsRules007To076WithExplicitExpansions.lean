module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules007To076WithExplicitExpansions
public import OSR.Toolkit.PowersAsMultipleAngleSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.1.12: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

end OSR.Rubi
