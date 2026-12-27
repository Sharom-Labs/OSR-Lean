module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_11.StatedRule003WithAssumedExpansion
public import OSR.Toolkit.AssumedExpansions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.1.2.11: rules that assume a right expansion of the integrand

All of these rules follow from one theorem (`OSR.Toolkit.AssumedExpansions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads
    rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_assumed_expansion {}

theorem rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion.heads
    rubi01_01_02_11Rule003XPowerTimesPolynomialTimesQuadraticBinomialPowerUnevaluatedAssumedExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_assumed_expansion {}

end OSR.Rubi
