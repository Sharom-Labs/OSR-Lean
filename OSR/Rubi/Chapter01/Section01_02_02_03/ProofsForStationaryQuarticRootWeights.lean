module

public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsOfWrittenQuarticEllipticRadicands

@[expose] public section

/-! # Constant quadratic radical in two quartic reductions

At `e = 0` the denominator's first radical is independent of `x`. Pull
its reciprocal outside, leaving either the quartic radical or its
reciprocal with precisely the original quartic radicand.
-/

namespace OSR.Rubi.StationaryQuarticRootWeight

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev z := Expr.int
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev sq (f : Expr) := Expr.pow f (z 2)
abbrev rt (f : Expr) := Expr.app2 .root f (z 2)
abbrev inv (f : Expr) := Expr.pow f (z (-1))
abbrev quadraticRoot := rt (add (v "d") (mul (v "e") (sq (v "x"))))
abbrev quarticRoot := rt (add (add (v "a") (mul (v "b") (sq (v "x"))))
  (mul (v "c") (.pow (v "x") (z 4))))
abbrev residual (reciprocal : Bool) := if reciprocal then inv quarticRoot else quarticRoot
abbrev body (reciprocal : Bool) := if reciprocal then mul (z 1) (inv (mul quadraticRoot quarticRoot))
  else mul quarticRoot (inv quadraticRoot)
abbrev result := mul (inv (rt (v "d"))) (v "I1")
abbrev slopeZero := Condition.eq (v "e") (z 0)

private theorem stationary_holds_of_laws {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (reciprocal : Bool) :
    ReductionHoldsForAllExponents I P "x" [slopeZero] (body reciprocal) result [("I1", residual reciprocal)] := by
  refine L.reductionHolds_of_linear_combination rfl fun env hc t ht => ?_
  have hz : env "e" = 0 := by
    simpa [slopeZero, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  let ρ := Function.update env "x" t
  let A := exprValue I P ρ quarticRoot
  let B := I.root (env "d") (2 : K)
  have eqB : exprValue I P ρ quadraticRoot = B := by simp [B, ρ, exprValue, Function.update, hz]
  have defB : TermIsDefined I P ρ quadraticRoot ↔ I.rootDefined (env "d") (2 : K) := by
    simp [ρ, TermIsDefined, exprValue, Function.update, hz]
  cases reciprocal with
  | false =>
    change TermIsDefined I P ρ quarticRoot ∧
      (TermIsDefined I P ρ quadraticRoot ∧ ((-1 : ℤ) < 0 → exprValue I P ρ quadraticRoot ≠ 0)) at ht
    have hB := ht.2.2 (by decide)
    rw [eqB] at hB
    refine ⟨⟨ht.1, trivial⟩, ?_, ?_⟩
    · simpa [B, result, TermIsDefined, exprValue, assignmentWithIntegrals] using And.intro (defB.mp ht.2.1) hB
    · simp [ρ, result, body, residual, exprValue, assignmentWithIntegrals, Function.update, hz, mul_comm]
  | true =>
    change True ∧ ((TermIsDefined I P ρ quadraticRoot ∧ TermIsDefined I P ρ quarticRoot) ∧
      ((-1 : ℤ) < 0 → exprValue I P ρ quadraticRoot * A ≠ 0)) at ht
    have hAB := ht.2.2 (by decide)
    rw [eqB] at hAB
    have hB := left_ne_zero_of_mul hAB
    have hA := right_ne_zero_of_mul hAB
    refine ⟨⟨⟨ht.2.1.2, fun _ => hA⟩, trivial⟩, ?_, ?_⟩
    · simpa [B, result, TermIsDefined, exprValue, assignmentWithIntegrals] using And.intro (defB.mp ht.2.1.1) hB
    · simp [ρ, result, body, residual, exprValue, assignmentWithIntegrals, Function.update, hz, mul_zpow, mul_comm]

end OSR.Rubi.StationaryQuarticRootWeight

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit StationaryQuarticRootWeight

/-- On the stationary denominator chart, remove just the constant root. -/
def rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtConstantDenominator : CalculusRule :=
  { rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted with
    id := rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedForm.id ++ "AtConstantDenominator"
    shape := .antiderivRec
    conditions := [slopeZero]
    result := result
    integrals := [("I1", residual true)] }

theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtConstantDenominator_holds_real :
    rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtConstantDenominator.HoldsForAllExponents .real :=
  stationary_holds_of_laws InterpretationLaws.real true

theorem rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtConstantDenominator_holds_complex :
    rubi01_02_02_03Rule102OneOverProductOfSqrtQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAtConstantDenominator.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_holds_of_laws InterpretationLaws.complex true)

/-- Move the constant reciprocal outside the integral of the original quartic root. -/
def rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtConstantDenominator : CalculusRule :=
  { rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAsPrinted with
    id := rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedForm.id ++ "AtConstantDenominator"
    shape := .antiderivRec
    conditions := [slopeZero]
    result := result
    integrals := [("I1", residual false)] }

theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtConstantDenominator_holds_real :
    rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtConstantDenominator.HoldsForAllExponents .real :=
  stationary_holds_of_laws InterpretationLaws.real false

theorem rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtConstantDenominator_holds_complex :
    rubi01_02_02_03Rule106SqrtQuarticTrinomialOverSqrtQuadraticBinomialClosedFormAtConstantDenominator.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_holds_of_laws InterpretationLaws.complex false)

end OSR.Rubi
