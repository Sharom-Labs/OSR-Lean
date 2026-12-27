module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Affine tangent expansions with real coefficients -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Only the denominator of the affine decomposition must be nonzero. -/
def rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients : CalculusRule :=
  { rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion with
    id := "integration.rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)]
    description := "Affine tangent expansion without an isotropic coefficient condition" }

def rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients_holds_real :
    rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients, rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, neg_one_mul] at hc hF ⊢
  simp only [assignmentWithIntegrals, exprValue, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, Function.update, String.reduceEq, ↓reduceIte, dite_false, dite_true,
    Int.cast_one, Int.cast_neg, zpow_neg, zpow_one, neg_one_mul]
  generalize Real.tan (env "e" + env "f" * x) = z at *
  have h₂ : env "c" + env "d" * z ≠ 0 := by tauto
  refine ⟨by aesop, by aesop, ?_⟩
  field_simp
  ring

/-- A point in the real domain with nonzero tangent slope and no isotropic coefficients. -/
private theorem real_instance_13 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s =>
      if s = "a" ∨ s = "d" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "x" then 0 else 1
    let r := rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionRealCoefficients, rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real]

/-- Only the denominator of the affine decomposition must be nonzero. -/
def rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients : CalculusRule :=
  { rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion with
    id := "integration.rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients"
    conditions := [.ne (.var "b") (.int 0)]
    description := "Affine tangent expansion without an isotropic coefficient condition" }

def rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients_holds_real :
    rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients, rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, neg_one_mul] at hc hF ⊢
  simp only [assignmentWithIntegrals, exprValue, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, Function.update, String.reduceEq, ↓reduceIte, dite_false, dite_true,
    Int.cast_one, Int.cast_neg, zpow_neg, zpow_one, neg_one_mul]
  generalize Real.tan (env "e" + env "f" * x) = z at *
  refine ⟨by aesop, by aesop, ?_⟩
  field_simp
  ring

/-- A point in the real domain with nonzero tangent slope and no isotropic coefficients. -/
private theorem real_instance_15 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s =>
      if s = "a" ∨ s = "d" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "x" then 0 else 1
    let r := rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansionRealCoefficients, rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real]

end OSR.Rubi
