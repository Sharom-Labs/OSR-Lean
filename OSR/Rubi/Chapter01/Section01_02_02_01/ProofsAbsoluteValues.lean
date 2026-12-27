module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-!
# Rubi section 1.2.2.1: a locally constant factor, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrected_holds_real : rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_02_02_01Rule006FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "u" = u, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  subst c0
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  obtain ⟨s0, hs0⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := fun x => a + b * x ^ n + c * x ^ (2 * n)) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_rpow_defined M0))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_rpow_defined M1))))) (by assumption)
  refine ⟨s0 * Real.exp ((p) * Real.log (c * (e ^ 2)⁻¹)), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have w3 : d + e * x ^ n ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = c * (e ^ 2)⁻¹ * (d + e * x ^ n) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c4))]; linear_combination c1
    have hv1 : b = ((-2) * c * d) / ((-1) * e) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c2 - (0) * hv0
    rw [hv0, hv1]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v4 : c * (e ^ 2)⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = (Real.log (c * (e ^ 2)⁻¹) + (2 * Real.log (d + e * x ^ n))) := by
    rw [e0]
    exact ((Real.log_mul v4 (pow_ne_zero 2 w3)).trans (congrArg₂ (· + ·) rfl (log_pow_of_natCast_eq (n := 2) (c := 2) (by norm_num) rfl)))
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
  · have core : (|a + b * x ^ n + c * x ^ (2 * n)| ^ p * (|d + e * x ^ n| ^ (2 * p))⁻¹) = Real.exp ((p) * Real.log (c * (e ^ 2)⁻¹)) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp ((p) * Real.log (c * (e ^ 2)⁻¹)) * |d + e * x ^ n| ^ (2 * p) = |a + b * x ^ n + c * x ^ (2 * n)| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (u * (d + e * x ^ n) ^ q * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (u * (d + e * x ^ n) ^ q * (s0)) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingCorrected.heads rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_02_02_01Rule008FunctionTimesTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  obtain ⟨s0, hs0⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := fun x => a + b * x ^ n + c * x ^ (2 * n)) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_rpow_defined M0))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_rpow_defined M1))))) (by assumption)
  refine ⟨s0 * Real.exp ((p) * Real.log (b ^ 2 * (4 * c)⁻¹)), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = b ^ 2 * (4 * c)⁻¹ * (1 + 2 * c * x ^ n * b⁻¹) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : 1 + 2 * c * x ^ n * b⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v4 : b ^ 2 * (4 * c)⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = (Real.log (b ^ 2 * (4 * c)⁻¹) + (2 * Real.log (1 + 2 * c * x ^ n * b⁻¹))) := by
    rw [e0]
    exact ((Real.log_mul v4 (pow_ne_zero 2 v3)).trans (congrArg₂ (· + ·) rfl (log_pow_of_natCast_eq (n := 2) (c := 2) (by norm_num) rfl)))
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
  · have core : (|a + b * x ^ n + c * x ^ (2 * n)| ^ p * (|1 + 2 * c * x ^ n * b⁻¹| ^ (2 * p))⁻¹) = Real.exp ((p) * Real.log (b ^ 2 * (4 * c)⁻¹)) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp ((p) * Real.log (b ^ 2 * (4 * c)⁻¹)) * |1 + 2 * c * x ^ n * b⁻¹| ^ (2 * p) = |a + b * x ^ n + c * x ^ (2 * n)| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]) * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]) * (s0)) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_02_02_01Rule019FunctionTimesBinomialPowerTimesTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  obtain ⟨s0, hs0⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := fun x => a + b * x ^ n + c * x ^ (2 * n)) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_rpow_defined M0))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_rpow_defined M1))))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have w3 : d + e * x ^ n ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = (d + e * x ^ n) * (a * d⁻¹ + c * x ^ n * e⁻¹) := by
    have hv0 : a = (d * (b * e + (-1) * c * d)) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c3))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v4 : a * d⁻¹ + c * x ^ n * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = (Real.log (d + e * x ^ n) + Real.log (a * d⁻¹ + c * x ^ n * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w3 v4).trans (congrArg₂ (· + ·) rfl rfl))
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
  · have core : (|a + b * x ^ n + c * x ^ (2 * n)| ^ p * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p) = |a + b * x ^ n + c * x ^ (2 * n)| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]) * (d + e * x ^ n) ^ q * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]) * (d + e * x ^ n) ^ q * (s0)) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewritingCorrected.heads rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_02_02_01Rule020FunctionTimesTwoBinomialPowersRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  obtain ⟨s0, hs0⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := fun x => a + c * x ^ (2 * n)) (p := p) (t := t)
    (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_rpow_defined M1))))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have w3 : d + e * x ^ n ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have e0 : a + c * x ^ (2 * n) = (d + e * x ^ n) * (a * d⁻¹ + c * x ^ n * e⁻¹) := by
    have hv0 : a = ((-1) * c * d ^ 2) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c3))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v4 : a * d⁻¹ + c * x ^ n * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ (2 * n)) = (Real.log (d + e * x ^ n) + Real.log (a * d⁻¹ + c * x ^ n * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w3 v4).trans (congrArg₂ (· + ·) rfl rfl))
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
  · have core : (|a + c * x ^ (2 * n)| ^ p * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p) = |a + c * x ^ (2 * n)| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]) * (d + e * x ^ n) ^ q * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x]) * (d + e * x ^ n) ^ q * (s0)) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_01Rule027QuarticPowerRewritingCorrected_holds_real : rubi01_02_02_01Rule027QuarticPowerRewritingCorrected.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_02_02_01Rule027QuarticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc hT ⊢
  clear hc
  try casesm* _ ∧ _
  obtain ⟨s0, hs0⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := fun x => b * x ^ 2 + c * x ^ 4) (p := p) (t := t)
    ((continuousAt_const.mul (continuousAt_id.pow 2)).add (continuousAt_const.mul (continuousAt_id.pow 4))) (by assumption)
  refine ⟨s0 * Real.exp (0), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have e0 : b * x ^ 2 + c * x ^ 4 = x ^ 2 * (b + c * x ^ 2) := by
    first | (field_simp; done) | (field_simp; ring)
  have v0 : x ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v1 : b + c * x ^ 2 ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (b * x ^ 2 + c * x ^ 4) = ((2 * Real.log (x)) + Real.log (b + c * x ^ 2)) := by
    rw [e0]
    exact ((Real.log_mul (pow_ne_zero 2 v0) v1).trans (congrArg₂ (· + ·) (log_pow_of_natCast_eq (n := 2) (c := 2) (by norm_num) rfl) rfl))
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
  · have core : (|b * x ^ 2 + c * x ^ 4| ^ p * (|x| ^ (2 * p) * |b + c * x ^ 2| ^ p)⁻¹) = Real.exp (0) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp (0) * (|x| ^ (2 * p) * |b + c * x ^ 2| ^ p) = |b * x ^ 2 + c * x ^ 4| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v0, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (1 * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (1 * (s0)) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrected.heads rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  refine ⟨Real.exp ((p) * Real.log (a)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < a + b * x ^ 2 + c * x ^ 4 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + b * x ^ 2 + c * x ^ 4 = a * (1 + 2 * c * x ^ 2 * b⁻¹) ^ 2 := by
    have hv0 : c = ((-1) * b ^ 2) / ((-4) * a) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v2 : 1 + 2 * c * x ^ 2 * b⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ 2 + c * x ^ 4) = (Real.log (a) + (2 * Real.log (1 + 2 * c * x ^ 2 * b⁻¹))) := by
    rw [e0]
    exact ((Real.log_mul c3 (pow_ne_zero 2 v2)).trans (congrArg₂ (· + ·) rfl (log_pow_of_natCast_eq (n := 2) (c := 2) (by norm_num) rfl)))
  have k0 : 0 < a := ((pos_iff_pos_of_mul_pos (e0 ▸ hQ0)).2 (by positivity))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((p) * Real.log (a)) * |1 + 2 * c * x ^ 2 * b⁻¹| ^ (2 * p) = (a + b * x ^ 2 + c * x ^ 4) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (1) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (1) * core)
      | (rw [← core]; ring)

end OSR.Rubi
