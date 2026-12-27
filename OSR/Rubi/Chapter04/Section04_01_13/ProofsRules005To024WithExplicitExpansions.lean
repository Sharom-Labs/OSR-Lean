module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_13.StatedRules005To024WithExplicitExpansions
public import OSR.Toolkit.PowersAsMultipleAngleSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.1.13: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected.heads
    rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")) {}

theorem rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected.heads
    rubi04_01_13Rule005PowerOfSinOfQuadraticUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")) {}

theorem rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected.heads
    rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")) {}

theorem rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected.heads
    rubi04_01_13Rule006PowerOfCosOfQuadraticUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")) {}

theorem rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected.heads
    rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")) {}

theorem rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected.heads
    rubi04_01_13Rule023LinearPowerTimesPowerOfSinOfQuadraticUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")) {}

theorem rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected.heads
    rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")) {}

theorem rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected.heads
    rubi04_01_13Rule024LinearPowerTimesPowerOfCosOfQuadraticUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")) {}

end OSR.Rubi
