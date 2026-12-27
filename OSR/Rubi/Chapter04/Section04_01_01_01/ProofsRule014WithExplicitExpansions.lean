module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRule014WithExplicitExpansions
public import OSR.Toolkit.BinomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.1.1.1: integrals with the expansion written out
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected.heads
    rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomial_expansion {}

theorem rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected.heads
    rubi04_01_01_01Rule014PowerOfLinearInSinUnevaluatedCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomial_expansion {}

end OSR.Rubi
