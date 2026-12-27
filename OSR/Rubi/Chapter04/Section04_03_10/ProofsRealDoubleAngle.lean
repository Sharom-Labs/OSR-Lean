module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Real double-angle rewriting of a power of an affine tangent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem tangent_double_angle {z : ℝ} (h : Real.cos z ≠ 0) :
    1 + Real.cos (2 * z) ≠ 0 ∧ Real.sin (2 * z) * (1 + Real.cos (2 * z))⁻¹ = Real.tan z := by
  have H : 1 + Real.cos (2 * z) = 2 * Real.cos z ^ 2 := by rw [Real.cos_two_mul]; ring
  rw [H, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  refine ⟨by positivity, ?_⟩
  field_simp

namespace Section04_03_10

def doubledAngle : Expr := .app2 .mul (.int 2) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))

def doubledCosDenominator : Expr := .app2 .add (.int 1) (.app1 .cos doubledAngle)

def doubledTangent : Expr := .app2 .mul (.app1 .sin doubledAngle) (.pow doubledCosDenominator (.int (-1)))

end Section04_03_10

/-- The double-angle rewrite can use a quotient instead of the complex-only reciprocal identity. -/
def rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal : CalculusRule :=
  { rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting with
    id := "integration.rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal"
    conditions := []
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") Section04_03_10.doubledTangent)) (.var "n")))]
    description := "Real double-angle quotient for an affine tangent, without coefficient or order tests" }

def rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal.heads : List HeadSemantics := []

open Lean.Parser.Tactic in
local macro "read_double_angle" loc:(location)? : tactic =>
  `(tactic| simp [rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal,
    rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting,
    Section04_03_10.doubledTangent, Section04_03_10.doubledAngle, Section04_03_10.doubledCosDenominator,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegrals, exprValue,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    realWithHeads_pow, pow_defined_iff_real, Real.rpow_neg_one] $[$loc]?)

theorem rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal.heads
      rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal,
    rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting,
    Section04_03_10.doubledTangent, Section04_03_10.doubledAngle, Section04_03_10.doubledCosDenominator] at hF ⊢
  read_rule at hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_neg_one] at hF ⊢
  obtain ⟨h0, ht⟩ := tangent_double_angle hF.2.1
  simp only [ht, h0, not_false_eq_true, true_or, true_and]
  refine ⟨⟨hF.1, hF.2.2⟩, ?_⟩
  simp [assignmentWithIntegrals, exprValue, evalWithPowers, Function.update, realWithHeads_pow,
    Real.rpow_neg_one, ht]

private theorem double_angle_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" ∨ s = "x" then 0 else 1
    let r := rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewritingDoubleAngleReal
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  read_double_angle
  norm_num [RealPowerIsDefined]

end OSR.Rubi
