module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRule009WithExplicitExpansions
public import OSR.Toolkit.PowersAsBinomialSums
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 2.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected.heads
    rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected.heads
    rubi02_01Rule009LinearPowerTimesPowerOfBinomialInExpUnevaluatedCorrected .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

end OSR.Rubi
