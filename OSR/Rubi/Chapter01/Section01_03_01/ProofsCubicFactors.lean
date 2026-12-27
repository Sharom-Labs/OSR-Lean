module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.StatedCubicFactors
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.NestedAbsolutePowers
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-!
# Rubi section 1.3.1: the factors of a cubic with a double root, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_03_01Rule019LinearPowerTimesCubicPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule019LinearPowerTimesCubicPowerRewritingCorrected.heads rubi01_03_01Rule019LinearPowerTimesCubicPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule019LinearPowerTimesCubicPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  simp only [rubi01_03_01Rule019LinearPowerTimesCubicPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hT ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc hT ⊢
  obtain ⟨hq1, hD⟩ := hc
  casesm* _ ∧ _
  have D : 0 < a + b * t + c * t ^ 2 + d * t ^ 3 ∨ a + b * t + c * t ^ 2 + d * t ^ 3 ≠ 0 ∧ ∃ k : ℤ, p = k := by assumption
  have h4 : 4 * (c ^ 2 + -1 * 3 * b * d) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hD)
  have fac : ∀ x : ℝ, a + b * x + c * x ^ 2 + d * x ^ 3 = (4 * (c ^ 2 + -1 * 3 * b * d) ^ 3)⁻¹ * ((c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) * ((b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) * (b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x))) := fun x => by
    rw [eq_inv_mul_iff_mul_eq₀ h4]
    linear_combination (27 * a * d ^ 2 + 27 * b * d ^ 2 * x - c ^ 3 - 9 * c ^ 2 * d * x) * hq1
  have h1 := ne_zero_of_rpow_defined D
  rw [fac t] at h1
  obtain ⟨-, h1⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨N0, h1⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨N1, -⟩ := mul_ne_zero_iff.1 h1
  have C0 : ContinuousAt (fun x : ℝ => c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x) t := by fun_prop
  have C1 : ContinuousAt (fun x : ℝ => b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x) t := by fun_prop
  have hq : IsPositiveMultipleNear (fun x : ℝ => a + b * x + c * x ^ 2 + d * x ^ 3) (fun x => |c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x| * (|b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x| * |b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x|)) t :=
    (((IsPositiveMultipleNear.abs C0 N0).mul ((IsPositiveMultipleNear.abs C1 N1).mul (IsPositiveMultipleNear.abs C1 N1))).const_mul (4 * (c ^ 2 + -1 * 3 * b * d) ^ 3)⁻¹).imp fun κ hκ =>
      hκ.mono fun x hx => ⟨hx.1, (fac x).trans hx.2⟩
  obtain ⟨κ, hκ⟩ := hq.rpow D
  refine ⟨κ, ?_⟩
  filter_upwards [hκ, C0.eventually_ne N0, C1.eventually_ne N1] with x hx n0 n1 hF
  obtain ⟨hM, hf⟩ := hx
  have hP : (|c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x| * (|b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x| * |b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x|)) ^ p = |c ^ 3 + -1 * 4 * b * c * d + 9 * a * d ^ 2 + d * (c ^ 2 + -1 * 3 * b * d) * x| ^ p * |b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x| ^ (2 * p) := by
    rw [Real.mul_rpow (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Real.rpow_mul (abs_nonneg _) 2 p, Real.rpow_two, pow_two |b * c + -1 * 9 * a * d + 2 * (c ^ 2 + -1 * 3 * b * d) * x|]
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
  · linear_combination (-((e + f * x) ^ m)) * hf

end OSR.Rubi
