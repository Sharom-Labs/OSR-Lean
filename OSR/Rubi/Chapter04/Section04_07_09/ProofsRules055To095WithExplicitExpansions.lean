module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules055To095WithExplicitExpansions
public import OSR.Toolkit.PowersAsMultipleAngleSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.7.9: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected.heads
    rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected.heads
    rubi04_07_09Rule055TwoPowersOfSinOfFunctionUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected.heads
    rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected.heads
    rubi04_07_09Rule056TwoPowersOfCosOfFunctionUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected.heads
    rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected.heads
    rubi04_07_09Rule057XPowerTimesTwoPowersOfSinOfFunctionRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .sin (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected.heads
    rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected.heads
    rubi04_07_09Rule058XPowerTimesTwoPowersOfCosOfFunctionRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .cos (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected.heads
    rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected.heads
    rubi04_07_09Rule060PowerOfSinOfFunctionTimesPowerOfCosOfFunctionUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected.heads
    rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected.heads
    rubi04_07_09Rule061XPowerTimesPowerOfSinOfFunctionTimesPowerOfCosOfFunctionRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.fn "v" (.args [(.var "x")]))) (.var "p")) (.pow (.app1 .cos (.fn "w" (.args [(.var "x")]))) (.var "q"))) {}

theorem rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected.heads
    rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) {}

theorem rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected.heads
    rubi04_07_09Rule094FunctionTimesTwoSinPowersRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) {}

theorem rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected.heads
    rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) {}

theorem rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected.heads
    rubi04_07_09Rule095FunctionTimesTwoCosPowersRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) {}

end OSR.Rubi
