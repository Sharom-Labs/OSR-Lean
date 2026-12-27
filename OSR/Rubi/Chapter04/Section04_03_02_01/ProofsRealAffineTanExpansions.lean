module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Affine tangent expansions with real coefficients -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Only the denominator of the affine decomposition must be nonzero. -/
def rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients : CalculusRule :=
  { rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion with
    id := "integration.rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
    description := "Affine tangent expansion without an isotropic coefficient condition" }

def rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients_holds_real :
    rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients, rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, neg_one_mul] at hc hF ⊢
  simp only [assignmentWithIntegrals, exprValue, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, Function.update, String.reduceEq, ↓reduceIte, dite_false, dite_true,
    Int.cast_one, Int.cast_neg, zpow_neg, zpow_one, neg_one_mul]
  generalize Real.tan (env "e" + env "f" * x) = z at *
  have h₁ : env "a" + env "b" * z ≠ 0 := (mul_ne_zero_iff.mp hF.2).1
  have h₂ : env "c" + env "d" * z ≠ 0 := (mul_ne_zero_iff.mp hF.2).2
  refine ⟨by aesop, by aesop, ?_⟩
  simp only [neg_mul, ← sub_eq_add_neg] at hc ⊢
  field_simp [hc]
  ring

/-- A point in the real domain with nonzero tangent slope and no isotropic coefficients. -/
private theorem real_instance_32 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s =>
      if s = "a" ∨ s = "d" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "x" then 0 else 1
    let r := rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansionRealCoefficients, rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real]

/-- Only the denominator of the affine decomposition must be nonzero. -/
def rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients : CalculusRule :=
  { rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion with
    id := "integration.rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.int 0)]
    description := "Affine tangent expansion without an isotropic coefficient condition" }

def rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients_holds_real :
    rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients, rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, neg_one_mul] at hc hF ⊢
  simp only [assignmentWithIntegrals, exprValue, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, Function.update, String.reduceEq, ↓reduceIte, dite_false, dite_true,
    Int.cast_one, Int.cast_neg, zpow_neg, zpow_one, neg_one_mul]
  generalize Real.tan (env "e" + env "f" * x) = z at *
  have h₂ : env "c" + env "d" * z ≠ 0 := by tauto
  refine ⟨by aesop, by aesop, ?_⟩
  simp only [neg_mul, ← sub_eq_add_neg] at hc ⊢
  field_simp [hc]
  ring

/-- A point in the real domain with nonzero tangent slope and no isotropic coefficients. -/
private theorem real_instance_43 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s =>
      if s = "a" ∨ s = "d" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "x" then 0 else 1
    let r := rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansionRealCoefficients, rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real]

end OSR.Rubi
