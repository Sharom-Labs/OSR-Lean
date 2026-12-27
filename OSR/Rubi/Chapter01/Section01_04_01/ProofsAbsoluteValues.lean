module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.NestedAbsolutePowers

@[expose] public section

/-!
# Rubi section 1.4.1: a locally constant factor of a nested power, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_04_01Rule048FunctionTimesLinearPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule048FunctionTimesLinearPowerRewritingCorrected.heads rubi01_04_01Rule048FunctionTimesLinearPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule048FunctionTimesLinearPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_04_01Rule048FunctionTimesLinearPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "q" = q, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have D0 : 0 < d * (a + b * t) ∨ d * (a + b * t) ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D1 : 0 < c * (d * (a + b * t)) ^ q ∨ c * (d * (a + b * t)) ^ q ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x) t := (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have N0 : a + b * t ≠ 0 := right_ne_zero_of_mul (ne_zero_of_rpow_defined D0)
  obtain ⟨κ, hκ⟩ : IsPositiveMultipleNear (fun x : ℝ => (c * (d * (a + b * x)) ^ q) ^ p) (fun x => (|a + b * x| ^ q) ^ p) t :=
    (((IsPositiveMultipleNear.abs C0 N0).const_mul d).rpow D0 |>.const_mul c |>.rpow D1)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|a + b * x| ^ q) ^ p = |a + b * x| ^ (p * q) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x])) * hf

theorem rubi01_04_01Rule049FunctionTimesLinearPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule049FunctionTimesLinearPowerRewritingCorrected.heads rubi01_04_01Rule049FunctionTimesLinearPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule049FunctionTimesLinearPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_04_01Rule049FunctionTimesLinearPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "n" = n, env "q" = q, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have D0 : 0 < a + b * t ∨ a + b * t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have D1 : 0 < d * (a + b * t) ^ n ∨ d * (a + b * t) ^ n ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D2 : 0 < c * (d * (a + b * t) ^ n) ^ q ∨ c * (d * (a + b * t) ^ n) ^ q ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x) t := (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
  have N0 : a + b * t ≠ 0 := ne_zero_of_rpow_defined D0
  obtain ⟨κ, hκ⟩ : IsPositiveMultipleNear (fun x : ℝ => (c * (d * (a + b * x) ^ n) ^ q) ^ p) (fun x => ((|a + b * x| ^ n) ^ q) ^ p) t :=
    (((IsPositiveMultipleNear.abs C0 N0).rpow D0 |>.const_mul d).rpow D1 |>.const_mul c |>.rpow D2)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : ((|a + b * x| ^ n) ^ q) ^ p = |a + b * x| ^ (n * p * q) := by
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x])) * hf

theorem rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCorrected.heads rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "q" = q, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have T0 : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have ht0 := ne_zero_of_rpow_defined T0
  have D0 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D1 : 0 < c * (a + b * t ^ n) ^ q ∨ c * (a + b * t ^ n) ^ q ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N0 : a + b * t ^ n ≠ 0 := ne_zero_of_rpow_defined D0
  obtain ⟨κ, hκ⟩ : IsPositiveMultipleNear (fun x : ℝ => (c * (a + b * x ^ n) ^ q) ^ p) (fun x => (|a + b * x ^ n| ^ q) ^ p) t :=
    ((IsPositiveMultipleNear.abs C0 N0).rpow D0 |>.const_mul c |>.rpow D1)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|a + b * x ^ n| ^ q) ^ p = |a + b * x ^ n| ^ (p * q) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x])) * hf

theorem rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingCorrected.heads rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_04_01Rule051FunctionTimesBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "q" = q, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have T0 : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have ht0 := ne_zero_of_rpow_defined T0
  have D0 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D1 : 0 < c * (a + b * t ^ n) ^ q ∨ c * (a + b * t ^ n) ^ q ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => 1 + b * x ^ n * a⁻¹) t := (continuousAt_const.add ((continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))).mul continuousAt_const))
  have N0 : 1 + b * t ^ n * a⁻¹ ≠ 0 := fun h => ne_zero_of_rpow_defined D0 (by
    have h1 : a + b * t ^ n = a * (1 + b * t ^ n * a⁻¹) := by field_simp
    rw [h1, h, mul_zero])
  have h0 : IsPositiveMultipleNear (fun x : ℝ => a + b * x ^ n) (fun x => |1 + b * x ^ n * a⁻¹|) t := by
    have h := (IsPositiveMultipleNear.abs C0 N0).const_mul a
    refine h.imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, ?_⟩
    rw [← hx.2]; field_simp
  obtain ⟨κ, hκ⟩ : IsPositiveMultipleNear (fun x : ℝ => (c * (a + b * x ^ n) ^ q) ^ p) (fun x => (|1 + b * x ^ n * a⁻¹| ^ q) ^ p) t :=
    (h0.rpow D0 |>.const_mul c |>.rpow D1)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|1 + b * x ^ n * a⁻¹| ^ q) ^ p = |1 + b * x ^ n * a⁻¹| ^ (p * q) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x])) * hf

theorem rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCorrected.heads rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "q" = q, env "c" = c, env "d" = d, env "r" = r, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have T0 : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have ht0 := ne_zero_of_rpow_defined T0
  have D0 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have D1 : 0 < c + d * t ^ n ∨ c + d * t ^ n ≠ 0 ∧ ∃ k : ℤ, r = k := by assumption
  have D2 : 0 < e * (a + b * t ^ n) ^ q * (c + d * t ^ n) ^ r ∨ e * (a + b * t ^ n) ^ q * (c + d * t ^ n) ^ r ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N0 : a + b * t ^ n ≠ 0 := ne_zero_of_rpow_defined D0
  have C1 : ContinuousAt (fun x : ℝ => c + d * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N1 : c + d * t ^ n ≠ 0 := ne_zero_of_rpow_defined D1
  obtain ⟨κ, hκ⟩ : IsPositiveMultipleNear (fun x : ℝ => (e * (a + b * x ^ n) ^ q * (c + d * x ^ n) ^ r) ^ p) (fun x => (|a + b * x ^ n| ^ q * |c + d * x ^ n| ^ r) ^ p) t :=
    ((((IsPositiveMultipleNear.abs C0 N0).rpow D0).const_mul e).mul ((IsPositiveMultipleNear.abs C1 N1).rpow D1) |>.rpow D2)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1] with x hx n0 n1 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|a + b * x ^ n| ^ q * |c + d * x ^ n| ^ r) ^ p = |a + b * x ^ n| ^ (p * q) * |c + d * x ^ n| ^ (p * r) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  have p1 := abs_pos.2 n1
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x])) * hf

theorem rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCorrected.heads rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "r" = r, env "p" = p, env "f" = f, env "c" = c, env "d" = d, env "s" = s, env "q" = q at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true] at hc hT ⊢
  clear hc
  casesm* _ ∧ _
  have T0 : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k := by assumption
  have ht0 := ne_zero_of_rpow_defined T0
  have D0 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, r = k := by assumption
  have D1 : 0 < e * (a + b * t ^ n) ^ r ∨ e * (a + b * t ^ n) ^ r ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have D2 : 0 < c + d * t ^ n ∨ c + d * t ^ n ≠ 0 ∧ ∃ k : ℤ, s = k := by assumption
  have D3 : 0 < f * (c + d * t ^ n) ^ s ∨ f * (c + d * t ^ n) ^ s ≠ 0 ∧ ∃ k : ℤ, q = k := by assumption
  have C0 : ContinuousAt (fun x : ℝ => a + b * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N0 : a + b * t ^ n ≠ 0 := ne_zero_of_rpow_defined D0
  have C1 : ContinuousAt (fun x : ℝ => c + d * x ^ n) t := (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (.inl ht0))))
  have N1 : c + d * t ^ n ≠ 0 := ne_zero_of_rpow_defined D2
  obtain ⟨κ, hκ⟩ : IsPositiveMultipleNear (fun x : ℝ => (e * (a + b * x ^ n) ^ r) ^ p * (f * (c + d * x ^ n) ^ s) ^ q) (fun x => (|a + b * x ^ n| ^ r) ^ p * (|c + d * x ^ n| ^ s) ^ q) t :=
    (((IsPositiveMultipleNear.abs C0 N0).rpow D0 |>.const_mul e |>.rpow D1).mul ((IsPositiveMultipleNear.abs C1 N1).rpow D2 |>.const_mul f |>.rpow D3))
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1] with x hx n0 n1 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|a + b * x ^ n| ^ r) ^ p * (|c + d * x ^ n| ^ s) ^ q = |a + b * x ^ n| ^ (p * r) * |c + d * x ^ n| ^ (q * s) := by
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    simp only [mul_comm, mul_left_comm]
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  have p1 := abs_pos.2 n1
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | exact hc
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · linear_combination (-((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [x])) * hf

end OSR.Rubi
