module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Absolute-value splittings with arbitrary defined real split orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The written absolute-value split allows every defined split order. -/
def rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit : CalculusRule :=
  { rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected with
    id := "integration.rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:96"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .eq (.var "mn2") (.app2 .mul (.int 2) (.var "mn")),
    .defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")] }

noncomputable def rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit.heads : List HeadSemantics :=
  rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads

theorem rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit.heads rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit.heads, rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit, rubi01_02_03_04Rule108XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "mn2" = mn2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  subst c1
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-1) * n = κ := by assumption
  have m3 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * ((-1) * n) = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ ((-1) * n) ≠ 0 := rpow_ne_zero_of_defined m2
  have m3n : x ^ (2 * ((-1) * n)) ≠ 0 := rpow_ne_zero_of_defined m3
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-1) * n) m0 m0 (-1) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q1e
  obtain ⟨q2, q2e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-2) * n) m0 m0 (-2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q2e
  obtain ⟨q3, q3e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * ((-1) * n)) m0 m0 (-2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q3e
  have hQ0 : 0 < a + b * x ^ ((-1) * n) + c * x ^ (2 * ((-1) * n)) :=
    RealRule.pos_of_not_int (p := p) c3 (by assumption)
  have e0 : a + b * x ^ ((-1) * n) + c * x ^ (2 * ((-1) * n)) = x ^ ((-2) * n) * (c + b * x ^ n + a * x ^ (2 * n)) := by
    simp only [q0e, q1e, q2e, q3e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : c + b * x ^ n + a * x ^ (2 * n) ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ ((-1) * n) + c * x ^ (2 * ((-1) * n))) = ((((-2) * n) * Real.log (x)) + Real.log (c + b * x ^ n + a * x ^ (2 * n))) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined q2) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined q2).trans (congrArg (((-2) * n) * ·) rfl)) rfl))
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
  · have core : Real.exp (0) * (|x| ^ ((-2) * (n * p)) * |c + b * x ^ n + a * x ^ (2 * n)| ^ p) = (a + b * x ^ ((-1) * n) + c * x ^ (2 * ((-1) * n))) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m * (d + e * x ^ n) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m * (d + e * x ^ n) ^ q) * core)
      | (rw [← core]; ring)

/-- The written absolute-value split allows every defined split order. -/
def rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit : CalculusRule :=
  { rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrected with
    id := "integration.rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:97"
    conditions := [.eq (.var "mn2") (.app2 .mul (.int (-2)) (.var "n")),
    .defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")] }

noncomputable def rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit.heads : List HeadSemantics :=
  rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrected.heads

theorem rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit.heads rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit.heads, rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit, rubi01_02_03_04Rule109XPowerTimesTwoBinomialPowersRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "mn2" = mn2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-2) * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ ((-2) * n) ≠ 0 := rpow_ne_zero_of_defined m2
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-2) * n) m0 m0 (-2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q1e
  have hQ0 : 0 < a + c * x ^ ((-2) * n) :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + c * x ^ ((-2) * n) = x ^ ((-2) * n) * (c + a * x ^ (2 * n)) := by
    simp only [q0e, q1e]
    first | (field_simp; done) | (field_simp; ring)
  have v1 : c + a * x ^ (2 * n) ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ ((-2) * n)) = ((((-2) * n) * Real.log (x)) + Real.log (c + a * x ^ (2 * n))) := by
    rw [e0]
    exact ((Real.log_mul (rpow_ne_zero_of_defined m2) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m2).trans (congrArg (((-2) * n) * ·) rfl)) rfl))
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
  · have core : Real.exp (0) * (|x| ^ ((-2) * (n * p)) * |c + a * x ^ (2 * n)| ^ p) = (a + c * x ^ ((-2) * n)) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m * (d + e * x ^ n) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m * (d + e * x ^ n) ^ q) * core)
      | (rw [← core]; ring)

/-- The written absolute-value split allows every defined split order. -/
def rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit : CalculusRule :=
  { rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected with
    id := "integration.rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:101"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")] }

noncomputable def rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit.heads : List HeadSemantics :=
  rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit.heads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit.heads, rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit, rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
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
  · have core : Real.exp (0) * (|x| ^ ((-1) * (n * p)) * |b + a * x ^ n + c * x ^ (2 * n)| ^ p) = (a + b * x ^ ((-1) * n) + c * x ^ n) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp hx, abs_rpow_eq_exp v1, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m * (d + e * x ^ n) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m * (d + e * x ^ n) ^ q) * core)
      | (rw [← core]; ring)

end OSR.Rubi
