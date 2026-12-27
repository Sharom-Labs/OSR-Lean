module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_06.StatedRule003WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.2.2.6: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion.heads
    rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion.heads
    rubi01_02_02_06Rule003XPowerTimesPolynomialInXSquaredTimesQuarticTrinomialPowerUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
