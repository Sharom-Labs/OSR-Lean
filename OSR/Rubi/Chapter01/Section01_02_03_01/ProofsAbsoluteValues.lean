module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-!
# Rubi section 1.2.3.1: a locally constant factor, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_03_01Rule011PowerOfXPowerSumRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_01Rule011PowerOfXPowerSumRewritingCorrected.heads rubi01_02_03_01Rule011PowerOfXPowerSumRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_01Rule011PowerOfXPowerSumRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_01Rule011PowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-1) * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ ((-1) * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-1) * n) m0 m0 (-1) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q1e
  have hQ0 : 0 < a + b * x ^ ((-1) * n) + c * x ^ n :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + b * x ^ ((-1) * n) + c * x ^ n = x ^ ((-1) * n) * (b + a * x ^ n + c * x ^ (2 * n)) := by
    simp only [q0e, q1e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : b + a * x ^ n + c * x ^ (2 * n) ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ ((-1) * n) + c * x ^ n) = ((((-1) * n) * Real.log (x)) + Real.log (b + a * x ^ n + c * x ^ (2 * n))) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m1) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m1).trans (congrArg (((-1) * n) * ·) rfl)) rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|x| ^ ((-1) * (n * p)) * |b + a * x ^ n + c * x ^ (2 * n)| ^ p) = (a + b * x ^ ((-1) * n) + c * x ^ n) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (1) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (1) * core)
      | (rw [← core]; ring)

theorem rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingCorrected_holds_real : rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingCorrected.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_02_03_01Version4_16Rule003TrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc hT ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  subst c0
  try casesm* _ ∧ _
  have M0 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have M1 : 0 < t ∨ t ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  obtain ⟨s0, hs0⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := fun x => a + b * x ^ n + c * x ^ (2 * n)) (p := p) (t := t)
    ((continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_rpow_defined M1))))).add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl (ne_zero_of_rpow_defined M0))))) (by assumption)
  refine ⟨s0 * Real.exp ((p) * Real.log ((4 * c)⁻¹)), ?_⟩
  filter_upwards [hs0] with x ⟨hQ0, r0⟩ hF
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = (4 * c)⁻¹ * (b + 2 * c * x ^ n) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c2))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v2 : b + 2 * c * x ^ n ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v3 : (4 * c)⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0; rw [e0] at h1; simp only [h0, zero_mul] at h1; exact h1 rfl
  have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = (Real.log ((4 * c)⁻¹) + (2 * Real.log (b + 2 * c * x ^ n))) := by
    rw [e0]
    exact ((Real.log_mul v3 (pow_ne_zero 2 v2)).trans (congrArg₂ (· + ·) rfl (log_pow_of_natCast_eq (n := 2) (c := 2) (by norm_num) rfl)))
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
  · have core : (|a + b * x ^ n + c * x ^ (2 * n)| ^ p * (|b + 2 * c * x ^ n| ^ (2 * p))⁻¹) = Real.exp ((p) * Real.log ((4 * c)⁻¹)) := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (s0) * core
      | (rw [← core]; ring)
      | (rw [← core]; field_simp)
  · have core : Real.exp ((p) * Real.log ((4 * c)⁻¹)) * |b + 2 * c * x ^ n| ^ (2 * p) = |a + b * x ^ n + c * x ^ (2 * n)| ^ p := by
      simp only [Real.sqrt_eq_rpow, abs_rpow_eq_exp hQ0, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    rw [r0]
    first
      | linear_combination (1 * (s0)) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (1 * (s0)) * core)
      | (rw [← core]; ring)

end OSR.Rubi
