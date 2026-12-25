module

public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules007To076WithExplicitExpansions
public import OSR.Toolkit.PowersAsMultipleAngleSums

@[expose] public section

/-!
# Rubi section 4.1.12: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule007PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule008PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule017PowerOfLinearInSinOfBinomialInLinearUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected.heads
    rubi04_01_12Rule018PowerOfLinearInCosOfBinomialInLinearUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule053XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule054XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule075XPowerTimesPowerOfLinearInSinOfBinomialUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected .real :=
  holdsForAllExponentsWithHeads_real_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

theorem rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected.heads
    rubi04_01_12Rule076XPowerTimesPowerOfLinearInCosOfBinomialUnevaluatedCorrected .complex :=
  holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")) {}

end OSR.Rubi
