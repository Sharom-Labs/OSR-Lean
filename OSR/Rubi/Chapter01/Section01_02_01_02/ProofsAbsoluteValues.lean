module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-!
# Rubi section 1.2.1.2: a locally constant factor, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewritingCorrected.heads rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_02_01_02Rule005LinearPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1⟩ := hc
  try casesm* _ ∧ _
  obtain ⟨s0, hs0⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := fun x => a + b * x + c * x ^ 2) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add (continuousAt_const.mul (continuousAt_id.pow 2))) (by assumption)
  refine ⟨s0 * Real.exp ((p) * Real.log (c⁻¹)), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have e0 : a + b * x + c * x ^ 2 = c⁻¹ * (b * 2⁻¹ + c * x) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c1))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : b * 2⁻¹ + c * x ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v2 : c⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x + c * x ^ 2) = (Real.log (c⁻¹) + (2 * Real.log (b * 2⁻¹ + c * x))) := by
    rw [e0]
    exact ((Real.log_mul v2 (pow_ne_zero 2 v1)).trans (congrArg₂ (· + ·) rfl (log_pow_of_natCast_eq (n := 2) (c := 2) (by norm_num) rfl)))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · have core : (|a + b * x + c * x ^ 2| ^ p * (|b * 2⁻¹ + c * x| ^ (2 * p))⁻¹) = Real.exp ((p) * Real.log (c⁻¹)) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp ((p) * Real.log (c⁻¹)) * |b * 2⁻¹ + c * x| ^ (2 * p) = |a + b * x + c * x ^ 2| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination ((d + e * x) ^ m * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x) ^ m * (s0)) * core)
      | (rw [← core]; ring)

theorem rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingCorrected_holds_real : rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingCorrected.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_02_01_02Rule041XPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "e" = e, env "m" = m, env "b" = b, env "c" = c, env "p" = p at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc hT ⊢
  clear hc
  try casesm* _ ∧ _
  obtain ⟨s0, hs0⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := fun x => b * x + c * x ^ 2) (p := p) (t := t)
    ((continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul (continuousAt_id.pow 2))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have e0 : b * x + c * x ^ 2 = x * (b + c * x) := by
    first | (field_simp; done) | (field_simp; ring)
  have v0 : x ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v1 : b + c * x ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (b * x + c * x ^ 2) = (Real.log (x) + Real.log (b + c * x)) := by
    rw [e0]
    exact ((Real.log_mul v0 v1).trans (congrArg₂ (· + ·) rfl rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · have core : (|b * x + c * x ^ 2| ^ p * (|x| ^ p * |b + c * x| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|x| ^ p * |b + c * x| ^ p) = |b * x + c * x ^ 2| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination ((e * x) ^ m * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((e * x) ^ m * (s0)) * core)
      | (rw [← core]; ring)

theorem rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrected.heads rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  refine ⟨Real.exp (((-1) * p) * Real.log (c)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < a + b * x + c * x ^ 2 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + b * x + c * x ^ 2 = c⁻¹ * (b * 2⁻¹ + c * x) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : b * 2⁻¹ + c * x ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x + c * x ^ 2) = ((-Real.log (c)) + (2 * Real.log (b * 2⁻¹ + c * x))) := by
    rw [e0]
    exact ((Real.log_mul (inv_ne_zero c3) (pow_ne_zero 2 v1)).trans (congrArg₂ (· + ·) ((Real.log_inv _).trans (congrArg Neg.neg rfl)) (log_pow_of_natCast_eq (n := 2) (c := 2) (by norm_num) rfl)))
  have k0 : 0 < c := inv_pos.1 ((pos_iff_pos_of_mul_pos (e0 ▸ hQ0)).2 (by positivity))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (((-1) * p) * Real.log (c)) * |b * 2⁻¹ + c * x| ^ (2 * p) = (a + b * x + c * x ^ 2) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((d + e * x) ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x) ^ m) * core)
      | (rw [← core]; ring)

theorem rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrected_holds_real : rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrected.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "e" = e, env "m" = m, env "b" = b, env "c" = c, env "p" = p at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc ⊢
  have c0 := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < b * x + c * x ^ 2 :=
    RealRule.pos_of_not_int (p := p) c0 (by assumption)
  have e0 : b * x + c * x ^ 2 = x * (b + c * x) := by
    first | (field_simp; done) | (field_simp; ring)
  have v0 : x ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v1 : b + c * x ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (b * x + c * x ^ 2) = (Real.log (x) + Real.log (b + c * x)) := by
    rw [e0]
    exact ((Real.log_mul v0 v1).trans (congrArg₂ (· + ·) rfl rfl))
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
      | exact .inl hQ0
      | exact hQ0.le
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|x| ^ p * |b + c * x| ^ p) = (b * x + c * x ^ 2) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((e * x) ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((e * x) ^ m) * core)
      | (rw [← core]; ring)

end OSR.Rubi
