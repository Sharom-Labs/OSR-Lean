module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules045To050WithExplicitExpansions
public import OSR.Toolkit.PowersAsExponentialSums
public import OSR.Toolkit.PowersAsMultipleAngleSums
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.7.7: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected.heads
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedCorrected .complex :=
  holdsOffAllCutsWithHeads_complex_of_trigonometric_exponentials {}

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected.heads
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected .complex :=
  holdsOffAllCutsWithHeads_complex_of_trigonometric_exponentials {}

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected.heads
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected .complex :=
  holdsOffAllCutsWithHeads_complex_of_trigonometric_exponentials {}

theorem rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected.heads
    rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.var "n"))) {}

theorem rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected.heads
    rubi04_07_07Rule045ExpTimesSinPowerTimesCosPowerRewritingCorrected .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.var "n"))) {}

theorem rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected.heads
    rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.var "n"))) {}

theorem rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected.heads
    rubi04_07_07Rule046XPowerTimesExpTimesSinPowerTimesCosPowerRewritingCorrected .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.var "n"))) {}

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles.heads
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "n")) {}

theorem rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles.heads
    rubi04_07_07Rule048ExpOfFunctionTimesPowerOfSinOfFunctionUnevaluatedMultipleAngles .complex :=
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "n")) {}

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles.heads
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_sum
    (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n")) {}

theorem rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles.heads
    rubi04_07_07Rule049ExpOfFunctionTimesPowerOfCosOfFunctionUnevaluatedMultipleAngles .complex :=
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_sum
    (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n")) {}

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles.heads
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "m")) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n"))) {}

theorem rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles.heads
    rubi04_07_07Rule050ExpOfFunctionTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingMultipleAngles .complex :=
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "m")) (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "n"))) {}

end OSR.Rubi
