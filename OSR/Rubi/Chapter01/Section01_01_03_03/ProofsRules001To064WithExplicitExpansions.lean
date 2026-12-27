module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To064WithExplicitExpansions
public import OSR.Toolkit.PowersAsBinomialSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.3.3: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_03_03Rule001TwoBinomialPowersUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

theorem rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_03_03Rule064TwoBinomialPowersUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

end OSR.Rubi
