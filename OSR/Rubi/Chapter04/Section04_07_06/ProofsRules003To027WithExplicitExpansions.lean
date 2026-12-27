module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules003To027WithExplicitExpansions
public import OSR.Toolkit.PowersAsMultipleAngleSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.7.6: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected.heads
    rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))) {}

theorem rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected.heads
    rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))) {}

theorem rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected.heads
    rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q"))) {}

theorem rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected.heads
    rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q"))) {}

theorem rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected.heads
    rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q"))) {}

theorem rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected.heads
    rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q"))) {}

theorem rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected.heads
    rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q"))) {}

theorem rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected.heads
    rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_multiple_angle_product_sum
    (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q"))) {}

end OSR.Rubi
