module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRule001WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 4.1.3.1: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion.heads
    rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion.heads
    rubi04_01_03_01Rule001SinPowerTimesPowerOfLinearInSinTimesLinearInSinUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
