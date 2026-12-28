module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_01_04_01.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Absolute-value rewrites at any defined split order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The absolute-value split allows every defined split order. -/
def rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrectedWithDefinedSplitOrder : CalculusRule :=
  { rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrected with
    id := "integration.rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrectedWithDefinedSplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:70"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .defined (.fn "k" (.args [(.var "q")])),
    .nint (.var "q")] }

noncomputable def rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrectedWithDefinedSplitOrder.heads : List HeadSemantics := rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrected.heads

theorem rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrectedWithDefinedSplitOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrectedWithDefinedSplitOrder.heads rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrectedWithDefinedSplitOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrectedWithDefinedSplitOrder.heads, rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrectedWithDefinedSplitOrder, rubi01_01_03_04Version4_16Rule070XPowerTimesTwoBinomialPowersRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "mn" = mn, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [q] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-1) * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ ((-1) * n) ≠ 0 := rpow_ne_zero_of_defined m2
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-1) * n) m0 m0 (-1) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have hQ0 : 0 < c + d * x ^ ((-1) * n) :=
    RealRule.pos_of_not_int (p := q) c2 (by assumption)
  have e0 : c + d * x ^ ((-1) * n) = x ^ ((-1) * n) * (d + c * x ^ n) := by
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : d + c * x ^ n ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (c + d * x ^ ((-1) * n)) = ((((-1) * n) * Real.log (x)) + Real.log (d + c * x ^ n)) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m2) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m2).trans (congrArg (((-1) * n) * ·) rfl)) rfl))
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
  · have core : Real.exp (0) * (|x| ^ ((-1) * (n * q)) * |d + c * x ^ n| ^ q) = (c + d * x ^ ((-1) * n)) ^ q := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m * (a + b * x ^ n) ^ p) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m * (a + b * x ^ n) ^ p) * core)
      | (rw [← core]; ring)

/-- The absolute-value split allows every defined split order. -/
def rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder : CalculusRule :=
  { rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrected with
    id := "integration.rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:43"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .defined (.fn "k" (.args [(.var "q")])),
    .nint (.var "q")] }

noncomputable def rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder.heads : List HeadSemantics := rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrected.heads

theorem rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder.heads rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder.heads, rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder, rubi01_01_03_05Rule019ThreeBinomialPowersRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "mn" = mn, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [q] = k at *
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
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-1) * n) m0 m0 (-1) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have hQ0 : 0 < c + d * x ^ ((-1) * n) :=
    RealRule.pos_of_not_int (p := q) c2 (by assumption)
  have e0 : c + d * x ^ ((-1) * n) = x ^ ((-1) * n) * (d + c * x ^ n) := by
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : d + c * x ^ n ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (c + d * x ^ ((-1) * n)) = ((((-1) * n) * Real.log (x)) + Real.log (d + c * x ^ n)) := by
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
  · have core : Real.exp (0) * (|x| ^ ((-1) * (n * q)) * |d + c * x ^ n| ^ q) = (c + d * x ^ ((-1) * n)) ^ q := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((a + b * x ^ n) ^ p * (e + f * x ^ n) ^ r) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((a + b * x ^ n) ^ p * (e + f * x ^ n) ^ r) * core)
      | (rw [← core]; ring)

/-- The absolute-value split allows every defined split order. -/
def rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder : CalculusRule :=
  { rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrected with
    id := "integration.rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .defined (.fn "k" (.args [(.var "q")])),
    .nint (.var "q")] }

noncomputable def rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder.heads : List HeadSemantics := rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrected.heads

theorem rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder.heads rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder.heads, rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrectedWithDefinedSplitOrder, rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "mn" = mn, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [q] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-1) * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ ((-1) * n) ≠ 0 := rpow_ne_zero_of_defined m2
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-1) * n) m0 m0 (-1) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have hQ0 : 0 < c + d * x ^ ((-1) * n) :=
    RealRule.pos_of_not_int (p := q) c2 (by assumption)
  have e0 : c + d * x ^ ((-1) * n) = x ^ ((-1) * n) * (d + c * x ^ n) := by
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : d + c * x ^ n ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (c + d * x ^ ((-1) * n)) = ((((-1) * n) * Real.log (x)) + Real.log (d + c * x ^ n)) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m2) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m2).trans (congrArg (((-1) * n) * ·) rfl)) rfl))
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
  · have core : Real.exp (0) * (|x| ^ ((-1) * (n * q)) * |d + c * x ^ n| ^ q) = (c + d * x ^ ((-1) * n)) ^ q := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m * (a + b * x ^ n) ^ p * (e + f * x ^ n) ^ r) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m * (a + b * x ^ n) ^ p * (e + f * x ^ n) ^ r) * core)
      | (rw [← core]; ring)

/-- The absolute-value split allows every defined split order. -/
def rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrectedWithDefinedSplitOrder : CalculusRule :=
  { rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrected with
    id := "integration.rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrectedWithDefinedSplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.4 Improper/1.1.4.1 (a x^j+b x^n)^p:12"
    conditions := [.defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")] }

noncomputable def rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrectedWithDefinedSplitOrder.heads : List HeadSemantics := rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrected.heads

theorem rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrectedWithDefinedSplitOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrectedWithDefinedSplitOrder.heads rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrectedWithDefinedSplitOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrectedWithDefinedSplitOrder.heads, rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrectedWithDefinedSplitOrder, rubi01_01_04_01Rule014PowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, j = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ j ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := n + (-1) * j) m0 m1 (1) (-1) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have hQ0 : 0 < a * x ^ j + b * x ^ n :=
    RealRule.pos_of_not_int (p := p) c1 (by assumption)
  have e0 : a * x ^ j + b * x ^ n = x ^ j * (a + b * x ^ (n + (-1) * j)) := by
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : a + b * x ^ (n + (-1) * j) ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a * x ^ j + b * x ^ n) = ((j * Real.log (x)) + Real.log (a + b * x ^ (n + (-1) * j))) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m1) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m1).trans (congrArg ((j) * ·) rfl)) rfl))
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
  · have core : Real.exp (0) * (|x| ^ (j * p) * |a + b * x ^ (n + (-1) * j)| ^ p) = (a * x ^ j + b * x ^ n) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (1) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (1) * core)
      | (rw [← core]; ring)

end OSR.Rubi
