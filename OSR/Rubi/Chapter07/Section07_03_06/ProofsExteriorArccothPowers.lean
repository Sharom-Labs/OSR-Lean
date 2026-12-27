module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules007To088WithFunctionFactor
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Powers of a positive ratio for real exponential arccoth rewrites -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem exterior_ratio {z : ℝ} (hz : z ≠ 0) (lo : -1 < z⁻¹) (hi : z⁻¹ < 1) :
    z - 1 ≠ 0 ∧ 0 < (z + 1) * (z - 1)⁻¹ ∧
      ∀ n : ℝ, Real.exp (n * Real.artanh z⁻¹) = ((z + 1) * (z - 1)⁻¹) ^ (n * (2 : ℝ)⁻¹) := by
  have hm : 0 < 1 - z⁻¹ := sub_pos.mpr hi
  have hd : z - 1 ≠ 0 := by
    intro h
    have he : z = 1 := sub_eq_zero.mp h
    simp [he] at hi
  have hr : (1 + z⁻¹) / (1 - z⁻¹) = (z + 1) * (z - 1)⁻¹ := by
    field_simp [hz, hm.ne', hd]
  have hp : 0 < (z + 1) * (z - 1)⁻¹ := hr ▸ div_pos (by linarith) hm
  refine ⟨hd, hp, fun n => ?_⟩
  rw [Real.artanh_eq_half_log ⟨lo.le, hi.le⟩, hr, Real.rpow_def_of_pos hp]
  congr 1
  ring

/-- On both components of the real arccoth domain the quotient is positive. -/
def rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor : CalculusRule :=
  { rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor with
    id := "integration.rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor"
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.fn "u" (.args [.var "x"]))
      (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "x")) (.int 1))
        (.pow (.app2 .sub (.app2 .mul (.var "a") (.var "x")) (.int 1)) (.int (-1))))
        (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) )]
    conditions := []
    offCutComplex := []
    description := "A positive ratio to a real power, with arbitrary factor u(x)" }

def rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor.heads : List HeadSemantics := []

theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor_holds_real :
    rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor.HoldsForAllExponentsWithHeads rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor, rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor] at hF ⊢
  read_rule at hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hF ⊢
  obtain ⟨hd, hp, he⟩ := exterior_ratio (z := env "a" * x) (by tauto) (by tauto) (by tauto)
  simp only [realWithHeads_pow, assignmentWithIntegrals, Function.update,
    ↓reduceIte, exprValue, dite_false, dite_true, pow_one]
  refine ⟨⟨hF.1, hd, (pow_defined_iff_real _ _ _).2 (Or.inl hp)⟩, ?_⟩
  simp only [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    Function.update, String.reduceEq, ↓reduceIte, dite_false, dite_true, Int.cast_one,
    Int.cast_ofNat, Int.cast_neg, zpow_neg, zpow_one, realWithHeads_pow]
  rw [he]
  rfl

private theorem exterior_ratio_instance_47 (sign : Bool) :
    let E : HeadInterpretation ℝ := {HeadInterpretation.none with
      fn := fun _ xs => xs.headD 0, fnDefined := fun _ _ => True}
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "x" then (if sign then 3 else -3) else 1
    let r := rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor
    DefinedWithPowers I P env r.body ∧ DefinedWithPowers I P env r.integrals[0]!.2 := by
  cases sign <;> simp only [rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingExteriorRealFunctionFactor, rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCutsFunctionFactor, List.getElem!_cons_zero]
  all_goals
    read_rule
    norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, RealPowerIsDefined]

/-- On both components of the real arccoth domain the quotient is positive. -/
def rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor : CalculusRule :=
  { rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor with
    id := "integration.rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor"
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.fn "u" (.args [.var "x"]))
      (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 1))
        (.pow (.app2 .sub (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 1)) (.int (-1))))
        (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) )]
    conditions := []
    offCutComplex := []
    description := "A positive ratio to a real power, with arbitrary factor u(x)" }

def rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor.heads : List HeadSemantics := []

theorem rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor_holds_real :
    rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor.HoldsForAllExponentsWithHeads rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor] at hF ⊢
  read_rule at hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hF ⊢
  obtain ⟨hd, hp, he⟩ := exterior_ratio (z := env "c" * (env "a" + env "b" * x)) (by tauto) (by tauto) (by tauto)
  simp only [realWithHeads_pow, assignmentWithIntegrals, Function.update,
    ↓reduceIte, exprValue, dite_false, dite_true, pow_one]
  refine ⟨⟨hF.1, hd, (pow_defined_iff_real _ _ _).2 (Or.inl hp)⟩, ?_⟩
  simp only [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    Function.update, String.reduceEq, ↓reduceIte, dite_false, dite_true, Int.cast_one,
    Int.cast_ofNat, Int.cast_neg, zpow_neg, zpow_one, realWithHeads_pow]
  rw [he]
  rfl

private theorem exterior_ratio_instance_82 (sign : Bool) :
    let E : HeadInterpretation ℝ := {HeadInterpretation.none with
      fn := fun _ xs => xs.headD 0, fnDefined := fun _ _ => True}
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "x" then (if sign then 3 else -3) else 1
    let r := rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor
    DefinedWithPowers I P env r.body ∧ DefinedWithPowers I P env r.integrals[0]!.2 := by
  cases sign <;> simp only [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingExteriorRealFunctionFactor, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewritingFunctionFactor, List.getElem!_cons_zero]
  all_goals
    read_rule
    norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, RealPowerIsDefined]

end OSR.Rubi
