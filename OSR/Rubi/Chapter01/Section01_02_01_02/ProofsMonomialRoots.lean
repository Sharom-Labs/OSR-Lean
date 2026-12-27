module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedMonomialRoots
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-!
# Rubi section 1.2.1.2: a root of a product with a power of x, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingCorrected.heads rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_02Rule077LinearPowerOverSqrtQuadraticRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "b" = b, env "c" = c at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  refine ⟨1, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(b * x + c * x ^ 2) ≠ 0 := by assumption
  have hP := radicand_pos_of_sqrt_ne_zero hR
  have fac : b * x + c * x ^ 2 = x * (b + c * x) := by ring
  have hv := hP.ne'
  rw [fac] at hv
  obtain ⟨n0, n1⟩ := mul_ne_zero_iff.1 hv
  have e : √(b * x + c * x ^ 2) = √|x| * √|b + c * x| := by
    rw [← abs_of_pos hP, fac, abs_mul]
    exact Real.sqrt_mul (abs_nonneg _) _
  have hM : √|x| * √|b + c * x| ≠ 0 := e ▸ hR
  have hx : 0 < |x| := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · rw [e, mul_inv_cancel₀ hM]
  · rw [e]; ring

theorem rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingCorrected.heads rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_02Version4_16Rule088LinearPowerOverSqrtQuadraticRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "b" = b, env "c" = c at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  refine ⟨1, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(b * x + c * x ^ 2) ≠ 0 := by assumption
  have hP := radicand_pos_of_sqrt_ne_zero hR
  have fac : b * x + c * x ^ 2 = x * (b + c * x) := by ring
  have hv := hP.ne'
  rw [fac] at hv
  obtain ⟨n0, n1⟩ := mul_ne_zero_iff.1 hv
  have e : √(b * x + c * x ^ 2) = √|x| * √|b + c * x| := by
    rw [← abs_of_pos hP, fac, abs_mul]
    exact Real.sqrt_mul (abs_nonneg _) _
  have hM : √|x| * √|b + c * x| ≠ 0 := e ▸ hR
  have hx : 0 < |x| := abs_pos.2 n0
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact .inl hx
  · rw [e, mul_inv_cancel₀ hM]
  · rw [e]; ring

end OSR.Rubi
