module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.SecondAffineQuadraticCancellation
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Second-factor cancellation in the full and binomial quadratic reductions

The common kernel treats both versions by switching the coefficient of `x`
in the quadratic. The written statements below keep the first resultant as a
selector but have no test for the second resultant. When the second resultant
vanishes, the replacement uses a polynomial quotient if the second affine
factor moves and extracts the unchanged power if that factor is stationary.
Neither replacement changes the integrand. The separate coverage module
combines them with the existing formula away from the zero resultant.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.SecondAffineQuadraticCancellation

/-- Restore the written selectors without changing the literal conclusion. -/
def rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAsPrinted : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion with
    id := rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:59"
    conditions := [.ne (add (squareExpr b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0),
      .ne (add (add (mul c (squareExpr (v "d"))) (neg (mul (mul b (v "d")) (v "e")))) (mul a (squareExpr (v "e")))) (z 0),
      .nint (v "m"), .nint n, .gt (v "m") (z 0), .gt (z (-1)) n] }

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion with
    id := rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.id ++ "AtSharedSecondFactor"
    conditions := movingTests true
    result := movingResult
    integrals := [("I1", movingResidual true)] }

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor_holds_real :
    rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (moving InterpretationLaws.real true)

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor_holds_complex :
    rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving InterpretationLaws.complex true)

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion with
    id := rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansion.id ++ "AtStationarySecondFactor"
    conditions := stationaryTests
    result := stationaryResult
    integrals := [("I1", stationaryResidual true)] }

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor_holds_real :
    rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (stationary InterpretationLaws.real true)

theorem rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor_holds_complex :
    rubi01_02_01_04Version4_16Rule059TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex true)

/-- Restore the written selectors without changing the literal conclusion. -/
def rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion with
    id := rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:60"
    conditions := [.ne (add (mul c (squareExpr (v "d"))) (mul a (squareExpr (v "e")))) (z 0),
      .nint (v "m"), .nint n, .gt (v "m") (z 0), .gt (z (-1)) n] }

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion with
    id := rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.id ++ "AtSharedSecondFactor"
    conditions := movingTests false
    result := movingResult
    integrals := [("I1", movingResidual false)] }

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor_holds_real :
    rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (moving InterpretationLaws.real false)

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor_holds_complex :
    rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtSharedSecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving InterpretationLaws.complex false)

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion with
    id := rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansion.id ++ "AtStationarySecondFactor"
    conditions := stationaryTests
    result := stationaryResult
    integrals := [("I1", stationaryResidual false)] }

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor_holds_real :
    rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (stationary InterpretationLaws.real false)

theorem rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor_holds_complex :
    rubi01_02_01_04Version4_16Rule060TwoLinearPowersOverQuadraticBinomialExpansionAtStationarySecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex false)

end OSR.Rubi
