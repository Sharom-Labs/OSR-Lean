module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules017To021AndVersion4_16Rule012WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.1.2: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected.heads
    rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected.heads
    rubi01_01_01_02Rule017TwoLinearPowersUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

theorem rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected.heads
    rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected.heads
    rubi01_01_01_02Rule021TwoLinearPowersUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

theorem rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected.heads
    rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected.heads
    rubi01_01_01_02Version4_16Rule012TwoLinearPowersUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
