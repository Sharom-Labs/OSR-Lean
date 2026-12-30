module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantAffinePower

@[expose] public section

/-! # A stationary first factor in the written weighted common-root rules

Pull out the original principal power when its affine base has zero
slope. These replacements work for all orders; they do not divide by
the leading coefficient or by an expression in the orders.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace StationaryWeightedCommonRoots

abbrev v := Expr.var
abbrev z := Expr.int
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev weight := add (v "f") (mul (v "g") (v "x"))
abbrev quadratic (full : Bool) := add
  (if full then add (v "a") (mul (v "b") (v "x")) else v "a") (mul (v "c") (.pow (v "x") (z 2)))
abbrev remaining (full : Bool) := mul weight (.pow (quadratic full) (v "p"))

end StationaryWeightedCommonRoots

open StationaryWeightedCommonRoots

/-- Preserve the literal formula and only its written mathematical selectors. -/
def rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:24"
    id := rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.int 0)] }

/-- Take the unchanged principal power of the stationary affine factor outside. -/
def rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted with
    id := rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm.id ++ "AtStationaryFirstFactor"
    shape := .antiderivRec
    result := mul (.pow (v "d") (v "m")) (v "I1")
    integrals := [("I1", remaining true)]
    conditions := [.eq (v "e") (z 0)] }

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor_holds_real :
    rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product
    (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor_holds_complex :
    rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product
    (by intros; rfl) (by intros; rfl) (by decide)

/-- Preserve the literal formula and only its written mathematical selectors. -/
def rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:25"
    id := rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.id ++ "AsPrinted"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.app2 .add (.var "p") (.int 1)))) (.int 0)] }

/-- Take the unchanged principal power of the stationary affine factor outside. -/
def rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted with
    id := rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.id ++ "AtStationaryFirstFactor"
    shape := .antiderivRec
    result := mul (.pow (v "d") (v "m")) (v "I1")
    integrals := [("I1", remaining false)]
    conditions := [.eq (v "e") (z 0)] }

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor_holds_real :
    rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product
    (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor_holds_complex :
    rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product
    (by intros; rfl) (by intros; rfl) (by decide)

/-- Preserve the literal formula and only its written mathematical selectors. -/
def rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:26"
    id := rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AsPrinted"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0)] }

/-- Take the unchanged principal power of the stationary affine factor outside. -/
def rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AtStationaryFirstFactor"
    shape := .antiderivRec
    result := mul (.pow (v "d") (v "m")) (v "I1")
    integrals := [("I1", remaining true)]
    conditions := [.eq (v "e") (z 0)] }

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor_holds_real :
    rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product
    (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor_holds_complex :
    rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product
    (by intros; rfl) (by intros; rfl) (by decide)

/-- Preserve the literal formula and only its written mathematical selectors. -/
def rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:27"
    id := rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0)] }

/-- Take the unchanged principal power of the stationary affine factor outside. -/
def rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted with
    id := rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "AtStationaryFirstFactor"
    shape := .antiderivRec
    result := mul (.pow (v "d") (v "m")) (v "I1")
    integrals := [("I1", remaining false)]
    conditions := [.eq (v "e") (z 0)] }

theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor_holds_real :
    rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| InterpretationLaws.real.reduction_holds_pull_constant_affine_power_from_product
    (by intros; rfl) (by intros; rfl) (by decide)

theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor_holds_complex :
    rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| InterpretationLaws.complex.reduction_holds_pull_constant_affine_power_from_product
    (by intros; rfl) (by intros; rfl) (by decide)

end OSR.Rubi
