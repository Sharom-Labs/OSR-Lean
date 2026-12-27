module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_04.StatedFactorPower
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.NestedAbsolutePowers
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-!
# Rubi section 1.1.4.4: the power of a multiple of x, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < c * t ∨ c * t ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have h1 := ne_zero_of_rpow_defined D
  have fac : ∀ x : ℝ, c * x = c * ((x)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  have N0 := h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have hq : IsPositiveMultipleNear (fun x : ℝ => c * x) (fun x => |x|) t :=
    ((IsPositiveMultipleNear.abs C0 N0).const_mul (c)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

theorem rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_01_04_04Rule004XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < c * t ∨ c * t ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have h1 := ne_zero_of_rpow_defined D
  have fac : ∀ x : ℝ, c * x = c * ((x)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  have N0 := h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have hq : IsPositiveMultipleNear (fun x : ℝ => c * x) (fun x => |x|) t :=
    ((IsPositiveMultipleNear.abs C0 N0).const_mul (c)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

theorem rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < c * t ∨ c * t ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have h1 := ne_zero_of_rpow_defined D
  have fac : ∀ x : ℝ, c * x = c * ((x)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  have N0 := h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have hq : IsPositiveMultipleNear (fun x : ℝ => c * x) (fun x => |x|) t :=
    ((IsPositiveMultipleNear.abs C0 N0).const_mul (c)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

theorem rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "c" = c, env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < c * t ∨ c * t ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have h1 := ne_zero_of_rpow_defined D
  have fac : ∀ x : ℝ, c * x = c * ((x)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  have N0 := h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have hq : IsPositiveMultipleNear (fun x : ℝ => c * x) (fun x => |x|) t :=
    ((IsPositiveMultipleNear.abs C0 N0).const_mul (c)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0] with x hx n0 hF
  obtain ⟨hM, hf⟩ := hx
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

end OSR.Rubi
