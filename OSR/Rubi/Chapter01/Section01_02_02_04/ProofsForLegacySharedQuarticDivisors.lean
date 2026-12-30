module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsForSharedQuarticDenominators
import OSR.FractionalPower.PrincipalValues.Transfer -- shake: keep

@[expose] public section

/-! # The 4.16.1 inverse-quartic expansions at a shared divisor

The published real and complex literal expansions already cover the
nonzero-resultant case. Reuse the same polynomial quotient and
stationary quadratic proofs as the modern release; the formulas keep
the original 4.16.1 input and locator.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.SharedQuarticDenominator

/-- Keep all written selectors, without shape-matching coefficient assumptions. -/
def rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion "AsWritten"
    [.ne (add (sq b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0), .gt (z (-1)) p, .gt (v "m") (z 2)] with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:59" }

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten with
    id := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AtSharedQuadraticFactor"
    conditions := tests true
    result := result
    integrals := [("I1", residual scale true)] }

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_real :
    rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (holds InterpretationLaws.real scale true)

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_complex :
    rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (holds InterpretationLaws.complex scale true)

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten with
    id := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AtConstantQuadraticDivisor"
    conditions := QuadraticDenominatorDegeneracies.guards false
    result := QuadraticDenominatorDegeneracies.result false
    integrals := QuadraticDenominatorDegeneracies.residuals false (mul scale (.pow (q true) p)) }

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_real :
    rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (QuadraticDenominatorDegeneracies.holds InterpretationLaws.real false (mul scale (.pow (q true) p)))

theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_complex :
    rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (QuadraticDenominatorDegeneracies.holds InterpretationLaws.complex false (mul scale (.pow (q true) p)))

/-- Keep all written selectors, without shape-matching coefficient assumptions. -/
def rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion "AsPrinted"
    [.gt (z (-1)) p, .gt (v "m") (z 2)] with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:60" }

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "AtSharedQuadraticFactor"
    conditions := tests false
    result := result
    integrals := [("I1", residual scale false)] }

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_real :
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (holds InterpretationLaws.real scale false)

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_complex :
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (holds InterpretationLaws.complex scale false)

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "AtConstantQuadraticDivisor"
    conditions := QuadraticDenominatorDegeneracies.guards false
    result := QuadraticDenominatorDegeneracies.result false
    integrals := QuadraticDenominatorDegeneracies.residuals false (mul scale (.pow (q false) p)) }

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_real :
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (QuadraticDenominatorDegeneracies.holds InterpretationLaws.real false (mul scale (.pow (q false) p)))

theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_complex :
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (QuadraticDenominatorDegeneracies.holds InterpretationLaws.complex false (mul scale (.pow (q false) p)))

/-- Keep all written selectors, without shape-matching coefficient assumptions. -/
def rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion "AsWritten"
    [.ne (add (sq b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0), .gt (z (-1)) p, .gt (v "m") (z 0)] with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:61" }

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten with
    id := rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AtSharedQuadraticFactor"
    conditions := tests true
    result := result
    integrals := [("I1", residual scale true)] }

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_real :
    rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (holds InterpretationLaws.real scale true)

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_complex :
    rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (holds InterpretationLaws.complex scale true)

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten with
    id := rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "AtConstantQuadraticDivisor"
    conditions := QuadraticDenominatorDegeneracies.guards false
    result := QuadraticDenominatorDegeneracies.result false
    integrals := QuadraticDenominatorDegeneracies.residuals false (mul scale (.pow (q true) p)) }

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_real :
    rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (QuadraticDenominatorDegeneracies.holds InterpretationLaws.real false (mul scale (.pow (q true) p)))

theorem rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_complex :
    rubi01_02_02_04Version4_16Rule061XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (QuadraticDenominatorDegeneracies.holds InterpretationLaws.complex false (mul scale (.pow (q true) p)))

/-- Keep all written selectors, without shape-matching coefficient assumptions. -/
def rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { quarticSourceWithSelectors rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion "AsPrinted"
    [.gt (z (-1)) p, .gt (v "m") (z 0)] with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:62" }

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "AtSharedQuadraticFactor"
    conditions := tests false
    result := result
    integrals := [("I1", residual scale false)] }

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_real :
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (holds InterpretationLaws.real scale false)

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor_holds_complex :
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (holds InterpretationLaws.complex scale false)

/-- Reduce the same source integrand on this quadratic denominator chart. -/
def rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted with
    id := rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "AtConstantQuadraticDivisor"
    conditions := QuadraticDenominatorDegeneracies.guards false
    result := QuadraticDenominatorDegeneracies.result false
    integrals := QuadraticDenominatorDegeneracies.residuals false (mul scale (.pow (q false) p)) }

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_real :
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts_real (QuadraticDenominatorDegeneracies.holds InterpretationLaws.real false (mul scale (.pow (q false) p)))

theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor_holds_complex :
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide) (QuadraticDenominatorDegeneracies.holds InterpretationLaws.complex false (mul scale (.pow (q false) p)))

end OSR.Rubi
