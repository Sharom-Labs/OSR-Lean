module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.StatedPolynomialFactors
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.NestedAbsolutePowers
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-!
# Rubi section 1.3.2: a polynomial without constant term, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_03_02Rule001FunctionTimesPolynomialPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule001FunctionTimesPolynomialPowerRewritingCorrected.heads rubi01_03_02Rule001FunctionTimesPolynomialPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule001FunctionTimesPolynomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_03_02Rule001FunctionTimesPolynomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  casesm* _ ∧ _
  have D : 0 < b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4 ∨ b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4 ≠ 0 ∧ ∃ κ : ℤ, p = κ := by assumption
  have h1 := ne_zero_of_rpow_defined D
  have fac : ∀ x : ℝ, b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = 1 * ((x) * (b + c * x + d * x ^ 2 + e * x ^ 3)) := fun x => by ring
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨N0, N1⟩ := mul_ne_zero_iff.1 h1
  have C0 : ContinuousAt (fun x : ℝ => x) t := by fun_prop
  have C1 : ContinuousAt (fun x : ℝ => b + c * x + d * x ^ 2 + e * x ^ 3) t := by fun_prop
  have hq : IsPositiveMultipleNear (fun x : ℝ => b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4) (fun x => |x| * |b + c * x + d * x ^ 2 + e * x ^ 3|) t :=
    (((IsPositiveMultipleNear.abs C0 N0).mul (IsPositiveMultipleNear.abs C1 N1)).const_mul (1)).imp fun κ hκ => hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1] with x hx n0 n1 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|x| * |b + c * x + d * x ^ 2 + e * x ^ 3|) ^ p = |x| ^ p * |b + c * x + d * x ^ 2 + e * x ^ 3| ^ p := Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
  simp only [hP] at hM hf
  casesm* _ ∧ _
  have p0 := abs_pos.2 n0
  have p1 := abs_pos.2 n1
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact .inl (by assumption) | exact hM.ne' | (intro h0; simp_all; done)
  · rw [hf, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one]
  · rw [hf]; ring

end OSR.Rubi
