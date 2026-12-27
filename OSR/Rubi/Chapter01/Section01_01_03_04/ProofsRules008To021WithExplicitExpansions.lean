module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules008To021WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion
public import OSR.Toolkit.PowersAsBinomialSums
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.3.4: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected.heads
    rubi01_01_03_04Rule008XPowerTimesTwoBinomialPowersUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

theorem rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected.heads
    rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_coefficient_expansion {} (by decide)

theorem rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected.heads
    rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_coefficient_expansion {} (by decide)

end OSR.Rubi
