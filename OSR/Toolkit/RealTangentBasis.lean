module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Expand a linear tangent factor in the real basis `1, tan θ` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace RealTangentBasis

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def tangent : Expr := .app1 .tan (add (.var "e") (mul (.var "f") (.var "x")))
def affine (c d : String) := add (.var c) (mul (.var d) tangent)
def weight := Expr.pow (affine "a" "b") (.var "m")
def weights := mul weight (.pow (affine "c" "d") (.var "n"))

def chart (r : CalculusRule) (w : Expr) (c d : String) : CalculusRule :=
  { r with
    shape := .antiderivRec
    x := "x"
    body := mul w (affine c d)
    result := add (mul (.var c) (.var "I1")) (mul (.var d) (.var "I2"))
    integrals := [("I1", w), ("I2", mul w tangent)]
    description := "Real expansion in the constant and tangent terms"
    conditions := [] }

open Lean.Parser.Tactic in
macro "read_tangent_basis" loc:(location)? : tactic =>
  `(tactic| simp [chart, weight, weights, tangent, affine, RealTangentBasis.add, RealTangentBasis.mul,
    ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, DefinedWithPowers, evalWithPowers, assignmentWithIntegrals, exprValue,
    Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, realWithHeads_pow] $[$loc]?)

private theorem split_right (w c d t : ℝ) : w * (c + d * t) = c * w + d * (w * t) := by ring

theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (two : Bool) :
    let v := if two then chart r weights "A" "B" else chart r weight "c" "d"
    v.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) v.body := by
  cases two <;> refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by rfl) ?_
  all_goals
    intro env _ x hF
    read_tangent_basis at hF ⊢
    exact ⟨by tauto, (split_right _ _ _ _).symm⟩

end RealTangentBasis

end OSR.Rubi
