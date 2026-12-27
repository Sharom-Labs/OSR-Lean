module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To007ByPartialFractions
public import OSR.Toolkit.PartialFractions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.1.4: integrals with the partial fractions written out

All of these rules follow from one theorem (`OSR.Toolkit.PartialFractions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedPartialFractions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedPartialFractions.heads
    rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedPartialFractions .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_linear_partial_fractions "a" "b" "c" "d" "m" "n" {} (by decide)

theorem rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedPartialFractions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedPartialFractions.heads
    rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluatedPartialFractions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_linear_partial_fractions "a" "b" "c" "d" "m" "n" {} (by decide)

theorem rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedPartialFractions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedPartialFractions.heads
    rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedPartialFractions .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_linear_partial_fractions "c" "d" "e" "f" "n" "p" {} (by decide)

theorem rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedPartialFractions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedPartialFractions.heads
    rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluatedPartialFractions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_linear_partial_fractions "c" "d" "e" "f" "n" "p" {} (by decide)

end OSR.Rubi
