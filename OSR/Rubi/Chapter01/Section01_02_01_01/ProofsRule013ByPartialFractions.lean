module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule013ByPartialFractions
public import OSR.Toolkit.PartialFractions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.2.1.1: integrals with the partial fractions written out

All of these rules follow from one theorem (`OSR.Toolkit.PartialFractions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions.heads
    rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_quadratic_partial_fractions {}

theorem rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions.heads
    rubi01_02_01_01Rule013QuadraticPowerUnevaluatedPartialFractions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_quadratic_partial_fractions {}

end OSR.Rubi
