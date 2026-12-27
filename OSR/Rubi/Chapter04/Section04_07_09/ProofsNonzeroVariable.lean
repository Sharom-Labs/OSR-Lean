module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedNonzeroVariable
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.7.9: a quotient with a denominator x -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.conditions rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.body rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.excluded := by
  intro env hcs t hF e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  simp only [rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero] at hc
  slope_values [rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero] at hc
  obtain rfl := List.mem_singleton.1 he
  have h : ∀ᶠ v in 𝓝[≠] t, v ≠ 0 := by
    rcases eq_or_ne t 0 with rfl | h
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds h)
  exact h.mono fun v hv => ⟨trivial, by simpa [evalWithPowers] using hv⟩

theorem rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.conditions (undefinedAtZerosOf rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.body rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.excluded) rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.result [] := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d at *
  obtain ⟨h1, a0, d0⟩ := hc
  obtain ⟨hW, x0⟩ := hF
  have W0 := (pow_ne_zero_iff two_ne_zero).1 hW
  have eW : d * x * I.sin (a * x) + c * I.cos (a * x) = c * I.cos (a * x) + d * x * I.sin (a * x) := add_comm _ _
  rw [eW]
  obtain ⟨W, w1⟩ : ∃ W, W = c * I.cos (a * x) + d * x * I.sin (a * x) := ⟨_, rfl⟩
  rw [← w1] at W0 ⊢
  refine ⟨⟨mul_ne_zero (pow_ne_zero 2 d0) x0, mul_ne_zero (mul_ne_zero (mul_ne_zero a0 d0) x0) W0⟩, ?_⟩
  linear_combination (norm := (field_simp; ring)) (-I.cos (a * x) / (a * d ^ 2 * x ^ 2 * W) - I.cos (a * x) * I.sin (a * x) / (a * d * x * W ^ 2)) * h1 - (1 / (d ^ 2 * x ^ 2 * W)) * w1

theorem rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.heads rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.heads], fun E _ => ⟨rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), (rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero_holds_of_laws (InterpretationLaws.realWithHeads E)).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.heads rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero.heads], fun E _ => ⟨rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), (rubi04_07_09Rule083CosSquaredOverSquareOfSumOfCosAndXClosedFormWhereVariableNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E)).antiderivative_holds_of_no_integrals⟩⟩

end OSR.Rubi
