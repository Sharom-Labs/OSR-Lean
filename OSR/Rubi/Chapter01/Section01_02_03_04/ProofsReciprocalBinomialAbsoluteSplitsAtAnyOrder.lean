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
def rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit : CalculusRule :=
  { rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected with
    id := "integration.rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:94"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .defined (.fn "k" (.args [(.var "q")])),
    .nint (.var "q"),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit.heads : List HeadSemantics :=
  rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads

theorem rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit.heads rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit.heads, rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrectedWithArbitrarySplit, rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [q] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  subst c0
  subst c1
  refine ⟨Real.exp ((q) * Real.log (e)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m3 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-1) * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m2
  have m3n : x ^ ((-1) * n) ≠ 0 := rpow_ne_zero_of_defined m3
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-1) * n) m0 m0 (-1) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q1e
  have hQ0 : 0 < d + e * x ^ ((-1) * n) :=
    RealRule.pos_of_not_int (p := q) c3 (by assumption)
  have e0 : d + e * x ^ ((-1) * n) = e * (x ^ ((-1) * n) * (1 + d * x ^ n * e⁻¹)) := by
    simp only [q0e, q1e]
    first | (field_simp; done) | (field_simp; ring)
  have v2 : 1 + d * x ^ n * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (d + e * x ^ ((-1) * n)) = (Real.log (e) + ((((-1) * n) * Real.log (x)) + Real.log (1 + d * x ^ n * e⁻¹))) := by
    rw [e0]
    exact ((Real.log_mul c4 (mul_ne_zero (rpow_ne_zero_of_defined m3) v2)).trans (congrArg₂ (· + ·) rfl ((Real.log_mul (rpow_ne_zero_of_defined m3) v2).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m3).trans (congrArg (((-1) * n) * ·) rfl)) rfl))))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c4, abs_rpow_eq_exp hx, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((q) * Real.log (e)) * (|x| ^ ((-1) * (n * q)) * |1 + d * x ^ n * e⁻¹| ^ q) = (d + e * x ^ ((-1) * n)) ^ q := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c4, abs_rpow_eq_exp hx, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m * (a + b * x ^ n + c * x ^ (2 * n)) ^ p) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m * (a + b * x ^ n + c * x ^ (2 * n)) ^ p) * core)
      | (rw [← core]; ring)

/-- The written absolute-value split allows every defined split order. -/
def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit : CalculusRule :=
  { rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrected with
    id := "integration.rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:95"
    conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "mn")),
    .defined (.fn "k" (.args [(.var "q")])),
    .nint (.var "q"),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit.heads : List HeadSemantics :=
  rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrected.heads

theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit.heads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit.heads, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrectedWithArbitrarySplit, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [q] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  refine ⟨Real.exp ((q) * Real.log (e)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, mn = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-2) * mn = κ := by assumption
  have m0n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ mn ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ ((-2) * mn) ≠ 0 := rpow_ne_zero_of_defined m2
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-2) * mn) m1 m1 (-2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-1) * mn) m1 m1 (-1) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q1e
  have hQ0 : 0 < d + e * x ^ mn :=
    RealRule.pos_of_not_int (p := q) c2 (by assumption)
  have e0 : d + e * x ^ mn = e * (x ^ mn * (1 + d * x ^ ((-1) * mn) * e⁻¹)) := by
    simp only [q0e, q1e]
    first | (field_simp; done) | (field_simp; ring)
  have v2 : 1 + d * x ^ ((-1) * mn) * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (d + e * x ^ mn) = (Real.log (e) + ((mn * Real.log (x)) + Real.log (1 + d * x ^ ((-1) * mn) * e⁻¹))) := by
    rw [e0]
    exact ((Real.log_mul c3 (mul_ne_zero (rpow_ne_zero_of_defined m1) v2)).trans (congrArg₂ (· + ·) rfl ((Real.log_mul (rpow_ne_zero_of_defined m1) v2).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m1).trans (congrArg ((mn) * ·) rfl)) rfl))))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c3, abs_rpow_eq_exp hx, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((q) * Real.log (e)) * (|x| ^ (mn * q) * |1 + d * x ^ ((-1) * mn) * e⁻¹| ^ q) = (d + e * x ^ mn) ^ q := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp c3, abs_rpow_eq_exp hx, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination (x ^ m * (a + c * x ^ ((-2) * mn)) ^ p) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m * (a + c * x ^ ((-2) * mn)) ^ p) * core)
      | (rw [← core]; ring)

end OSR.Rubi
