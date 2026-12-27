module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedNonzeroRadicandSplit
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IsolatedSumZeros
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Rubi section 4.3.2.1: a split of the square root of c + d tan(e + f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The same root split works with real coefficients on the nonzero denominator domain. -/
def rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients : CalculusRule :=
  { rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero with
    id := "integration.rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients"
    conditions := [.ne (.var "a") (.int 0),
      .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
      .or (.ne (.var "f") (.int 0))
        (.ne (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.var "e")))) (.int 0))]
    description := "Real affine tangent square-root split away from zeros of the denominator root" }

def rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.conditions rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.body rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.excluded := by
  intro env hcs t hF e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  simp only [rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients, rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, provenanceFromRecoveredIntegrationRulesAndRubi, variableExpression, integerExpression] at hc
  slope_values [rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients] at hc
  obtain rfl := List.mem_singleton.1 he
  have h : ∀ᶠ w in 𝓝[≠] t, I.tanDefined (env "e" + env "f" * w) →
      env "c" + env "d" * I.tan (env "e" + env "f" * w) ≠ 0 := by
    by_cases hf : env "f" = 0
    · have h0 := hc.2.2.resolve_left (fun h => h hf)
      exact .of_forall fun w _ => by simpa [hf] using h0.2
    · filter_upwards [eventually_mul_cos_add_mul_sin_ne_zero L (c := env "c") (d := env "d")
        (e := env "e") (f := env "f") hc.2.1 hf t] with w hw hT hzero
      have c0 := L.fn.tan_ne _ hT
      apply hw
      rw [L.fn.tan_eq] at hzero
      field_simp at hzero
      linear_combination hzero
  filter_upwards [h, nhdsWithin_le_nhds hF] with w hw hD
  have hT : I.tanDefined (env "e" + env "f" * w) := by
    simp [rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients, rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero, Toolkit.sumExpression, Toolkit.productExpression, rootExpression, provenanceFromRecoveredIntegrationRulesAndRubi, variableExpression, integerExpression, DefinedWithPowers, evalWithPowers] at hD
    tauto
  exact ⟨by simpa [DefinedWithPowers, evalWithPowers] using hT, by simpa [evalWithPowers] using hw hT⟩

theorem rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.conditions (undefinedAtZerosOf rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.body rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.excluded) rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.result rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients, rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, provenanceFromRecoveredIntegrationRulesAndRubi, variableExpression, integerExpression, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  have a0 : a ≠ 0 := hc.1
  obtain ⟨⟨⟨hT, hX⟩, -, hY⟩, -, y0⟩ := hF
  have y1 := L.root_sq _ hY
  have r0 : I.root (c + d * I.tan (e + f * x)) 2 ≠ 0 := fun h => y0 (by rw [← y1, h]; ring)
  refine ⟨⟨⟨⟨hT, hX⟩, ⟨hT, hY⟩, r0⟩, ⟨⟨hT, hX⟩, hT⟩, ⟨hT, hY⟩, r0⟩, ⟨a0, a0⟩, ?_⟩
  generalize I.root (a + b * I.tan (e + f * x)) 2 = X
  generalize I.root (c + d * I.tan (e + f * x)) 2 = Y at *
  linear_combination (norm := (field_simp; ring)) (-X / Y) * y1

theorem rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.heads rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients.heads], fun E _ => ⟨rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

private theorem real_radical_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s =>
      if s = "a" ∨ s = "d" then 2 else if s = "c" then 3 else if s = "e" ∨ s = "x" then 0 else 1
    let r := rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedAtZerosOf r.body r.excluded) := by
  simp only [rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzeroRealCoefficients, rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    undefinedAtZerosOf, Toolkit.sumExpression, Toolkit.productExpression, rootExpression, variableExpression, integerExpression]
  read_rule
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_two, realWithHeads_pow, Real.rpow_two]

end OSR.Rubi
