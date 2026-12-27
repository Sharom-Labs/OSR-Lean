module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedNonzeroRadicandSplit
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IsolatedSumZeros
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Rubi section 4.3.2.1: a split of the square root of c + d tan(e + f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.conditions rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.body rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.excluded := by
  intro env hcs t hF e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  simp only [rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, provenanceFromRecoveredIntegrationRulesAndRubi, variableExpression, integerExpression] at hc
  slope_values [rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero] at hc
  obtain rfl := List.mem_singleton.1 he
  have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
    by_contra! h
    exact hc.2.2.1 (by rw [h.1, h.2]; ring)
  have h := eventually_mul_cos_add_mul_sin_ne_zero L (c := env "c") (d := env "d") (e := env "e") (f := env "f") hc.2.2.1 (by tauto) t
  filter_upwards [h, nhdsWithin_le_nhds hF] with v hv hD
  have hT : I.tanDefined (env "e" + env "f" * v) := by
    simp [rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, provenanceFromRecoveredIntegrationRulesAndRubi, variableExpression, integerExpression, DefinedWithPowers, evalWithPowers] at hD
    tauto
  have c0 := L.fn.tan_ne _ hT
  have h0 : env "c" + env "d" * I.tan (env "e" + env "f" * v) ≠ 0 := by
    intro h3
    apply hv
    rw [L.fn.tan_eq] at h3
    field_simp at h3
    linear_combination h3
  exact ⟨by simpa [DefinedWithPowers, evalWithPowers] using hT, by simpa [evalWithPowers] using h0⟩

theorem rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.conditions (undefinedAtZerosOf rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.body rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.excluded) rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.result rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, rootExpression, provenanceFromRecoveredIntegrationRulesAndRubi, variableExpression, integerExpression, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2, -, f0⟩ := hc
  have a0 : a ≠ 0 := by
    rintro rfl
    exact h1 (by rw [(pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination h2)]; ring)
  obtain ⟨⟨⟨hT, hX⟩, -, hY⟩, -, y0⟩ := hF
  have y1 := L.root_sq _ hY
  have r0 : I.root (c + d * I.tan (e + f * x)) 2 ≠ 0 := fun h => y0 (by rw [← y1, h]; ring)
  refine ⟨⟨⟨⟨hT, hX⟩, ⟨hT, hY⟩, r0⟩, ⟨⟨hT, hX⟩, hT⟩, ⟨hT, hY⟩, r0⟩, ⟨a0, a0⟩, ?_⟩
  generalize I.root (a + b * I.tan (e + f * x)) 2 = X
  generalize I.root (c + d * I.tan (e + f * x)) 2 = Y at *
  linear_combination (norm := (field_simp; ring)) (-X / Y) * y1

theorem rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.heads rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.heads], fun E _ => ⟨rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

end OSR.Rubi
