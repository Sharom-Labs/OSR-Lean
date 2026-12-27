module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # A real split of an affine numerator over an affine tangent square root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace RealTangentRootSplit

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def inv (v : Expr) := Expr.pow v (.int (-1))
def sq (v : Expr) := Expr.pow v (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def angle := add (.var "e") (mul (.var "f") (.var "x"))
def tangent := Expr.app1 .tan angle
def base := add a (mul b tangent)
def affine := add (.var "c") (mul (.var "d") (.var "x"))
def root := Expr.app2 .root base (.int 2)
def factor := mul affine (inv (mul base root))
def quad := add (.int 1) (sq tangent)
def delta := add (sq a) (sq b)

end RealTangentRootSplit

open RealTangentRootSplit

/-- Split the real reciprocal square root without suppressing the quadratic remainder. -/
def rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansionRealRemainder : CalculusRule :=
  { rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion with
    id := "integration.rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansionRealRemainder"
    body := mul affine (inv root)
    conditions := [.ne a (.int 0)]
    result := mul (inv (mul (.int 2) a))
      (add (add (.var "I1") (mul (sq a) (.var "I2"))) (mul (.app1 .neg delta) (.var "I3")))
    integrals := [("I1", mul affine root), ("I2", mul factor quad), ("I3", mul factor (sq tangent))]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real reciprocal tangent-root expansion retaining the quadratic remainder" }

def rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansionRealRemainder.heads : List HeadSemantics := []

open Lean.Parser.Tactic in
local macro "read_root_split" loc:(location)? : tactic =>
  `(tactic| simp [rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansionRealRemainder,
    tangent, angle, base, affine, RealTangentRootSplit.delta, RealTangentRootSplit.root,
    RealTangentRootSplit.factor, quad, RealTangentRootSplit.add, RealTangentRootSplit.mul,
    RealTangentRootSplit.inv, RealTangentRootSplit.sq, RealTangentRootSplit.a, RealTangentRootSplit.b,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, ConditionHoldsWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one] $[$loc]?)

theorem rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansionRealRemainder_holds_real :
    rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansionRealRemainder.HoldsForAllExponentsWithHeads
      rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansionRealRemainder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  read_root_split at hc hF ⊢
  obtain ⟨⟨hcos, hU⟩, hR⟩ := hF
  have hroot := hR
  have hsq := Real.sq_sqrt hU
  have hU0 : env "a" + env "b" * Real.tan (env "e" + env "f" * x) ≠ 0 := by
    intro h
    exact hroot (by simp [h])
  simp [hc, hcos, hU, hU0, hroot]
  generalize Real.tan (env "e" + env "f" * x) = t at hU0 hroot hsq ⊢
  generalize √(env "a" + env "b" * t) = u at hroot hsq ⊢
  field_simp [hc, hroot, hU0]
  rw [hsq]
  ring

private theorem root_split_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" then -1 else 1
    let r := rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansionRealRemainder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  read_root_split

end OSR.Rubi
