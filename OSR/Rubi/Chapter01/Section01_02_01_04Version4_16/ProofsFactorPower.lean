module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedFactorPower
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.NestedAbsolutePowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.TwoLocalFactors

@[expose] public section

/-!
# Rubi section 1.2.1.4: the power of a multiple of x, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected_excluded_points_isolated {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected.conditions rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected.body rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected.excluded := by
  refine L.excluded_point_isolated fun env _ t hF => ?_
  have h1 := hF.self_of_nhds
  simp [rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected, TermIsDefined, exprValue] at h1
  have h2 : ∀ᶠ v in 𝓝[≠] t, env "d" + -(env "e") * v ≠ 0 := by
    by_cases he : env "e" = 0
    · refine .of_forall fun v => ?_
      simpa [he] using h1.2
    · exact eventually_ne_zero_linear _ (neg_ne_zero.2 he) t
  filter_upwards [h2] with v hv
  simpa [TermIsDefined, exprValue] using hv

theorem rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected.heads rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected.heads], fun E _ => ?_⟩
  refine ⟨rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected_excluded_points_isolated (InterpretationLaws.realWithHeads E), .holds_away_from_excluded_expression _ ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_two_locally_constant_factors (by decide) fun env hc t hT => ?_
  simp only [rubi01_02_01_04Version4_16Rule104XPowerTimesQuadraticBinomialPowerOverLinearExpansionCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < g * t ∨ g * t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have N0 : t ≠ 0 := right_ne_zero_of_mul (ne_zero_of_rpow_defined D)
  have C0 : ContinuousAt (fun x : ℝ => x) t := continuousAt_id
  obtain ⟨κ, hκ⟩ := ((IsPositiveMultipleNear.abs C0 N0).const_mul g).rpow D
  refine ⟨d * κ, -e * κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  have h1 : d + -1 * e * x ≠ 0 := by assumption
  have h2 : d + e * x ≠ 0 := by assumption
  have h3 : d ^ 2 + -1 * e ^ 2 * x ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + -1 * e * x) * (d + e * x) by ring]
    exact mul_ne_zero h1 h2
  have h4 : (d + e * x)⁻¹ = (d + -1 * e * x) * (d ^ 2 + -1 * e ^ 2 * x ^ 2)⁻¹ := by
    rw [show d ^ 2 + -1 * e ^ 2 * x ^ 2 = (d + -1 * e * x) * (d + e * x) by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ h1, one_mul]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]
    linear_combination (-1 * e * κ) * mul_inv_cancel₀ hM.ne'
  · rw [hf, h4]
    ring

end OSR.Rubi
