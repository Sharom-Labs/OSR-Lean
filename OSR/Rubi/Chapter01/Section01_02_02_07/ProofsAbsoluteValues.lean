module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Heads.Polynomial
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-!
# Rubi section 1.2.2.7: a locally constant factor, with absolute values
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingCorrected_holds_real : rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingCorrected.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_07Rule009QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < a + b * x ^ 2 + c * x ^ 4 := radicand_pos_of_sqrt_ne_zero (by
    first | assumption | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *))
  have e0 : a + b * x ^ 2 + c * x ^ 4 = (A + B * x ^ 2) * (a * A⁻¹ + c * x ^ 2 * B⁻¹) := by
    have hv0 : a = (A * (B * b + (-1) * A * c)) / (B ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c2))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v2 : A + B * x ^ 2 ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v3 : a * A⁻¹ + c * x ^ 2 * B⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ 2 + c * x ^ 4) = (Real.log (A + B * x ^ 2) + Real.log (a * A⁻¹ + c * x ^ 2 * B⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul v2 v3).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (√|A + B * x ^ 2| * √|a * A⁻¹ + c * x ^ 2 * B⁻¹|)⁻¹ = (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((A + B * x ^ 2) * (d + e * x ^ 2)⁻¹) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((A + B * x ^ 2) * (d + e * x ^ 2)⁻¹) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingCorrected_holds_real : rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingCorrected.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_07Rule010QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < a + c * x ^ 4 := radicand_pos_of_sqrt_ne_zero (by
    first | assumption | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *))
  have e0 : a + c * x ^ 4 = (A + B * x ^ 2) * (a * A⁻¹ + c * x ^ 2 * B⁻¹) := by
    have hv0 : a = ((-1) * c * A ^ 2) / (B ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c2))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v2 : A + B * x ^ 2 ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v3 : a * A⁻¹ + c * x ^ 2 * B⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ 4) = (Real.log (A + B * x ^ 2) + Real.log (a * A⁻¹ + c * x ^ 2 * B⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul v2 v3).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (√|A + B * x ^ 2| * √|a * A⁻¹ + c * x ^ 2 * B⁻¹|)⁻¹ = (√(a + c * x ^ 4))⁻¹ := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((A + B * x ^ 2) * (d + e * x ^ 2)⁻¹) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((A + B * x ^ 2) * (d + e * x ^ 2)⁻¹) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected.heads rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected.heads, Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have w2 : d + e * x ^ 2 ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + b * x ^ 2 + c * x ^ 4 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * x ^ 2 * e⁻¹) := by
    have hv0 : a = (d * (b * e + (-1) * c * d)) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c4))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : a * d⁻¹ + c * x ^ 2 * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ 2 + c * x ^ 4) = (Real.log (d + e * x ^ 2) + Real.log (a * d⁻¹ + c * x ^ 2 * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w2 v3).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|d + e * x ^ 2| ^ p * |a * d⁻¹ + c * x ^ 2 * e⁻¹| ^ p) = (a + b * x ^ 2 + c * x ^ 4) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [x]) * (d + e * x ^ 2) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [x]) * (d + e * x ^ 2) ^ q) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected.heads rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected.heads, Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have w2 : d + e * x ^ 2 ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + c * x ^ 4 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * x ^ 2 * e⁻¹) := by
    have hv0 : a = ((-1) * c * d ^ 2) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c4))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : a * d⁻¹ + c * x ^ 2 * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ 4) = (Real.log (d + e * x ^ 2) + Real.log (a * d⁻¹ + c * x ^ 2 * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w2 v3).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|d + e * x ^ 2| ^ p * |a * d⁻¹ + c * x ^ 2 * e⁻¹| ^ p) = (a + c * x ^ 4) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [x]) * (d + e * x ^ 2) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Px" [x]) * (d + e * x ^ 2) ^ q) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingCorrected_holds_real : rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingCorrected.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_07Version4_16Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < a + b * x ^ 2 + c * x ^ 4 := radicand_pos_of_sqrt_ne_zero (by
    first | assumption | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *))
  have e0 : a + b * x ^ 2 + c * x ^ 4 = (A + B * x ^ 2) * (a * A⁻¹ + c * x ^ 2 * B⁻¹) := by
    have hv0 : a = (A * (B * b + (-1) * A * c)) / (B ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c2))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v2 : A + B * x ^ 2 ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v3 : a * A⁻¹ + c * x ^ 2 * B⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ 2 + c * x ^ 4) = (Real.log (A + B * x ^ 2) + Real.log (a * A⁻¹ + c * x ^ 2 * B⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul v2 v3).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (√|A + B * x ^ 2| * √|a * A⁻¹ + c * x ^ 2 * B⁻¹|)⁻¹ = (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((A + B * x ^ 2) * (d + e * x ^ 2)⁻¹) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((A + B * x ^ 2) * (d + e * x ^ 2)⁻¹) * core)
      | (rw [← core]; ring)

theorem rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingCorrected_holds_real : rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingCorrected.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_07Version4_16Rule014QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "A" = A, env "B" = B, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have hQ0 : 0 < a + c * x ^ 4 := radicand_pos_of_sqrt_ne_zero (by
    first | assumption | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *))
  have e0 : a + c * x ^ 4 = (A + B * x ^ 2) * (a * A⁻¹ + c * x ^ 2 * B⁻¹) := by
    have hv0 : a = ((-1) * c * A ^ 2) / (B ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c2))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v2 : A + B * x ^ 2 ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have v3 : a * A⁻¹ + c * x ^ 2 * B⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ 4) = (Real.log (A + B * x ^ 2) + Real.log (a * A⁻¹ + c * x ^ 2 * B⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul v2 v3).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (√|A + B * x ^ 2| * √|a * A⁻¹ + c * x ^ 2 * B⁻¹|)⁻¹ = (√(a + c * x ^ 4))⁻¹ := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp v2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((A + B * x ^ 2) * (d + e * x ^ 2)⁻¹) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((A + B * x ^ 2) * (d + e * x ^ 2)⁻¹) * core)
      | (rw [← core]; ring)

end OSR.Rubi
