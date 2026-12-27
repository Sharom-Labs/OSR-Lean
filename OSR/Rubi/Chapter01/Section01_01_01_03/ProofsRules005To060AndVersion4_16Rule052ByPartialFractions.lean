module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules005To060AndVersion4_16Rule052ByPartialFractions
public import OSR.Toolkit.PartialFractions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.1.3: integrals with the partial fractions written out

All of these rules follow from one theorem (`OSR.Toolkit.PartialFractions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions.heads
    rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_linear_partial_fractions "c" "d" "e" "f" "n" "p" {} (by decide)

theorem rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions.heads
    rubi01_01_01_03Rule005LinearTimesTwoLinearPowersUnevaluatedPartialFractions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_linear_partial_fractions "c" "d" "e" "f" "n" "p" {} (by decide)

theorem rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions.heads
    rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_linear_partial_fractions "a" "b" "c" "d" "m" "n" {} (by decide)

theorem rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions.heads
    rubi01_01_01_03Rule060ThreeLinearPowersUnevaluatedPartialFractions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_linear_partial_fractions "a" "b" "c" "d" "m" "n" {} (by decide)

theorem rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions.heads
    rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_linear_partial_fractions "a" "b" "c" "d" "m" "n" {} (by decide)

theorem rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions.heads
    rubi01_01_01_03Version4_16Rule052ThreeLinearPowersUnevaluatedPartialFractions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_linear_partial_fractions "a" "b" "c" "d" "m" "n" {} (by decide)

end OSR.Rubi
