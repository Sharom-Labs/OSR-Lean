module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Real absolute-value rewrites at an arbitrary defined shift -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private noncomputable def shiftSample : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fn := fun _ _ => 1 / 4, fnDefined := fun _ _ => True }

private noncomputable def shiftSampleEnv (b : ℝ) (name : String) : ℝ :=
  if name = "n" ∨ name = "n2" ∨ name = "mn" ∨ name = "mn2" then 0
  else if name = "p" ∨ name = "q" then 1 / 2 else if name = "b" then b else 1

private theorem shift_sample_not_int (i : ℕ) (hi : i = 2 ∨ i = 4) : ¬ ∃ z : ℤ, (1 / i : ℝ) = z := by
  rcases hi with rfl | rfl <;> rintro ⟨z,hz⟩
  · have h : ((2*z : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact (by omega : 2*z ≠ 1) (by exact_mod_cast h)
  · have h : ((4*z : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact (by omega : 4*z ≠ 1) (by exact_mod_cast h)

private theorem shift_half_not_int : ¬ ∃ z : ℤ, (1/2 : ℝ) = z := shift_sample_not_int 2 (.inl rfl)
private theorem shift_quarter_not_int : ¬ ∃ z : ℤ, (1/4 : ℝ) = z := shift_sample_not_int 4 (.inr rfl)

/-- Require a value of the shift, not an integer shift. -/
def rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift : CalculusRule :=
  { rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingCorrected with
    id := "integration.rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:45"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .eq (.var "mn2") (.app2 .mul (.int 2) (.var "mn")),
    .defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")] }

noncomputable def rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.heads := rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingCorrected.heads

theorem rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.heads rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.heads, rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift, rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingCorrected, ConditionHoldsWithPowers, Expr.args, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "mn2" = mn2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  subst c1
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-1) * n = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * ((-1) * n) = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ ((-1) * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ (2 * ((-1) * n)) ≠ 0 := rpow_ne_zero_of_defined m2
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
      | linear_combination ((d + e * x ^ n) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x ^ n) ^ q) * core)
      | (rw [← core]; ring)

/-- The source has a value with a shift of one quarter. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation shiftSample
    let P := PowerExtension.realWithHeads shiftSample
    let env := shiftSampleEnv 1
    AllConditionsHold I P env rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.conditions ∧
      TermIsDefined I P env rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.body ∧
      ¬ AllConditionsHold I P env rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingCorrected.conditions := by
  norm_num [rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift, rubi01_02_03_03Rule055BinomialPowerTimesTrinomialPowerRewritingCorrected, shiftSample, shiftSampleEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_zero, Real.rpow_natCast, Real.rpow_neg_one, String.reduceEq, intValue?_eq_some_iff,
    shift_half_not_int, shift_quarter_not_int]

/-- Require a value of the shift, not an integer shift. -/
def rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift : CalculusRule :=
  { rubi01_02_03_03Rule056TwoBinomialPowersRewritingCorrected with
    id := "integration.rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:46"
    conditions := [.eq (.var "mn2") (.app2 .mul (.int (-2)) (.var "n")),
    .defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")] }

noncomputable def rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift.heads := rubi01_02_03_03Rule056TwoBinomialPowersRewritingCorrected.heads

theorem rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift.heads rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift.heads, rubi01_02_03_03Rule056TwoBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift, rubi01_02_03_03Rule056TwoBinomialPowersRewritingCorrected, ConditionHoldsWithPowers, Expr.args, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "mn2" = mn2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-2) * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ ((-2) * n) ≠ 0 := rpow_ne_zero_of_defined m1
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
    exact ((Real.log_mul (rpow_ne_zero_of_defined m1) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m1).trans (congrArg (((-2) * n) * ·) rfl)) rfl))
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
      | linear_combination ((d + e * x ^ n) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x ^ n) ^ q) * core)
      | (rw [← core]; ring)

/-- The source has a value with a shift of one quarter. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation shiftSample
    let P := PowerExtension.realWithHeads shiftSample
    let env := shiftSampleEnv 1
    AllConditionsHold I P env rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift.conditions ∧
      TermIsDefined I P env rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift.body ∧
      ¬ AllConditionsHold I P env rubi01_02_03_03Rule056TwoBinomialPowersRewritingCorrected.conditions := by
  norm_num [rubi01_02_03_03Rule056TwoBinomialPowersRewritingWithDefinedRealShift, rubi01_02_03_03Rule056TwoBinomialPowersRewritingCorrected, shiftSample, shiftSampleEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_zero, Real.rpow_natCast, Real.rpow_neg_one, String.reduceEq, intValue?_eq_some_iff,
    shift_half_not_int, shift_quarter_not_int]

/-- Require a value of the shift, not an integer shift. -/
def rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift : CalculusRule :=
  { rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingCorrected with
    id := "integration.rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:48"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p")] }

noncomputable def rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift.heads := rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads

theorem rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift.heads rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift.heads, rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift, rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingCorrected, ConditionHoldsWithPowers, Expr.args, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "p" = p at *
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
      | linear_combination ((d + e * x ^ n) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x ^ n) ^ q) * core)
      | (rw [← core]; ring)

/-- The source has a value with a shift of one quarter. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation shiftSample
    let P := PowerExtension.realWithHeads shiftSample
    let env := shiftSampleEnv 1
    AllConditionsHold I P env rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift.conditions ∧
      TermIsDefined I P env rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift.body ∧
      ¬ AllConditionsHold I P env rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingCorrected.conditions := by
  norm_num [rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingWithDefinedRealShift, rubi01_02_03_03Rule058BinomialPowerTimesPowerOfXPowerSumRewritingCorrected, shiftSample, shiftSampleEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_zero, Real.rpow_natCast, Real.rpow_neg_one, String.reduceEq, intValue?_eq_some_iff,
    shift_half_not_int, shift_quarter_not_int]

end OSR.Rubi
