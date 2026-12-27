module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRule035WithExplicitExpansions
public import OSR.Toolkit.PowersAsMultipleAngleSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.7.5: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected.heads
    rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_shifted_cosine_product (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
    (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))
    (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "r"))
    (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "s")) "p" "q" {}

theorem rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected.heads
    rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_shifted_cosine_product (.fn "F" (.args [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]))
    (.fn "G" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))
    (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "r"))
    (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "s")) "p" "q" {}

end OSR.Rubi
