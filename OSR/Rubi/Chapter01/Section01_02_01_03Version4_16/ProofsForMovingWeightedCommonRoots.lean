module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsForStationaryWeightedCommonRoots
public import OSR.Toolkit.LinearCombination -- shake: keep
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Remove an affine weight by shifting the first power

Write the linear weight as a constant plus a multiple of the moving
base. The two residual integrals are unweighted, at adjacent orders of
that base. No root, leading coefficient, determinant, or order divisor
is needed, and the integer shift preserves the original power branch.
-/

namespace OSR.Toolkit.AffineWeightPowerNormalization

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev d := v "d"
abbrev e := v "e"
abbrev f := v "f"
abbrev g := v "g"
abbrev m := v "m"
abbrev x := v "x"
abbrev base := add d (mul e x)
abbrev weight := add f (mul g x)
abbrev first := Expr.pow base m
abbrev raised := Expr.pow base (add m (z 1))
abbrev cs := [Condition.ne e (z 0)]
abbrev slope := mul g (.pow e (z (-1)))
abbrev intercept := add f (mul (mul (z (-1)) d) slope)
abbrev result := add (mul intercept (v "I1")) (mul slope (v "I2"))
abbrev source (H : Expr) := mul (mul first weight) H
abbrev residuals (H : Expr) : List (String × Expr) := [("I1", mul first H), ("I2", mul raised H)]

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- Express a linear weight in the coordinate `d+e*t`. -/
theorem weight_eq (d e f g t : K) (he : e ≠ 0) :
    f + g*t = (f-d*(g*e⁻¹)) + (g*e⁻¹)*(d+e*t) := by
  field_simp <;> ring

/-- Use only the definedness inherited from the source, also for the shifted order. -/
theorem holds (L : InterpretationLaws I P) (H : Expr) :
    ReductionHoldsForAllExponents I P "x" cs (source H) result (residuals H) := by
  refine L.reductionHolds_of_linear_combination (by simp only [residuals, List.map_cons, List.map_nil]; decide) fun env hc t ht => ?_
  let ρ := Function.update env "x" t
  let A := env "d"+env "e"*t
  let U := P.pow A (env "m")
  have he : env "e" ≠ 0 := by simpa [cs, e, v, z, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  have h : P.powDefined A (env "m") ∧ TermIsDefined I P ρ H := by
    simpa [source, first, weight, base, mul, add, d, e, f, g, m, x, z, v, TermIsDefined,
      Expr.closed, Expr.varList, exprValue, ρ, A, Function.update] using ht
  have hp := L.shift 1 1 h.1 (v := A) (e := env "m"+1) (r := U*A) rfl (by push_cast; ring) (by simp [U])
  refine ⟨?_, ?_, ?_⟩
  · simpa [residuals, first, raised, base, add, mul, d, e, m, x, z, v, AllIntegrandsDefined, TermIsDefined,
      Expr.closed, Expr.varList, exprValue, ρ, A, Function.update] using And.intro h (And.intro hp.1 h.2)
  · simp [result, intercept, slope, residuals, add, mul, d, e, f, g, z, v, TermIsDefined, exprValue,
      assignmentWithIntegrals, he]
  · have hv := weight_eq (env "d") (env "e") (env "f") (env "g") t he
    have hshift := hp.2
    dsimp only [A] at hshift
    have hEq : (env "f"-env "d"*(env "g"*(env "e")⁻¹))*(U*exprValue I P ρ H) +
        (env "g"*(env "e")⁻¹)*((U*A)*exprValue I P ρ H) = (U*(env "f"+env "g"*t))*exprValue I P ρ H := by
      rw [hv]
      ring
    simpa [source, result, intercept, slope, residuals, weight, first, raised, base, add, mul,
      d, e, f, g, m, x, z, v, exprValue, assignmentWithIntegrals, ρ, A, U, Function.update,
      hshift, sub_eq_add_neg, neg_mul] using hEq

end OSR.Toolkit.AffineWeightPowerNormalization

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit.AffineWeightPowerNormalization

abbrev commonRootRemainingPower (full : Bool) : Expr := .pow
  (add (if full then add (v "a") (mul (v "b") x) else v "a") (mul (v "c") (.pow x (z 2)))) (v "p")

/-- Remove the affine weight without changing either power in the source. -/
def rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted with
    id := rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm.id ++ "ByAffineWeightNormalization"
    shape := .antiderivRec
    result := result
    integrals := residuals (commonRootRemainingPower true)
    conditions := cs }

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization_holds_real :
    rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds OSR.Toolkit.InterpretationLaws.real (commonRootRemainingPower true))

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization_holds_complex :
    rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds OSR.Toolkit.InterpretationLaws.complex (commonRootRemainingPower true))

/-- Remove the affine weight without changing either power in the source. -/
def rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted with
    id := rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.id ++ "ByAffineWeightNormalization"
    shape := .antiderivRec
    result := result
    integrals := residuals (commonRootRemainingPower false)
    conditions := cs }

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization_holds_real :
    rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds OSR.Toolkit.InterpretationLaws.real (commonRootRemainingPower false))

theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization_holds_complex :
    rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds OSR.Toolkit.InterpretationLaws.complex (commonRootRemainingPower false))

/-- Remove the affine weight without changing either power in the source. -/
def rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "ByAffineWeightNormalization"
    shape := .antiderivRec
    result := result
    integrals := residuals (commonRootRemainingPower true)
    conditions := cs }

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization_holds_real :
    rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds OSR.Toolkit.InterpretationLaws.real (commonRootRemainingPower true))

theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization_holds_complex :
    rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds OSR.Toolkit.InterpretationLaws.complex (commonRootRemainingPower true))

/-- Remove the affine weight without changing either power in the source. -/
def rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted with
    id := rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "ByAffineWeightNormalization"
    shape := .antiderivRec
    result := result
    integrals := residuals (commonRootRemainingPower false)
    conditions := cs }

theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization_holds_real :
    rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds OSR.Toolkit.InterpretationLaws.real (commonRootRemainingPower false))

theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization_holds_complex :
    rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (holds OSR.Toolkit.InterpretationLaws.complex (commonRootRemainingPower false))

end OSR.Rubi
