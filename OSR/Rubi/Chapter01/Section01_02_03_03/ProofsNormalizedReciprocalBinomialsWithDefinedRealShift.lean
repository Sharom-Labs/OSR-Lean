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
def rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift : CalculusRule :=
  { rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingCorrected with
    id := "integration.rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:43"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .defined (.fn "k" (.args [(.var "q")])),
    .nint (.var "q"),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.heads := rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingCorrected.heads

theorem rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.heads rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.heads, rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift, rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingCorrected, ConditionHoldsWithPowers, Expr.args, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [q] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  subst c0
  subst c1
  refine ⟨Real.exp ((q) * Real.log (e)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-1) * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ ((-1) * n) ≠ 0 := rpow_ne_zero_of_defined m2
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
    exact ((Real.log_mul c4 (mul_ne_zero (rpow_ne_zero_of_defined m2) v2)).trans (congrArg₂ (· + ·) rfl ((Real.log_mul (rpow_ne_zero_of_defined m2) v2).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m2).trans (congrArg (((-1) * n) * ·) rfl)) rfl))))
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
      | linear_combination ((a + b * x ^ n + c * x ^ (2 * n)) ^ p) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((a + b * x ^ n + c * x ^ (2 * n)) ^ p) * core)
      | (rw [← core]; ring)

/-- The source has a value with a shift of one quarter. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation shiftSample
    let P := PowerExtension.realWithHeads shiftSample
    let env := shiftSampleEnv 1
    AllConditionsHold I P env rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.conditions ∧
      TermIsDefined I P env rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.body ∧
      ¬ AllConditionsHold I P env rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingCorrected.conditions := by
  norm_num [rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift, rubi01_02_03_03Rule051BinomialPowerTimesTrinomialPowerRewritingCorrected, shiftSample, shiftSampleEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_zero, Real.rpow_natCast, Real.rpow_neg_one, String.reduceEq, intValue?_eq_some_iff,
    shift_half_not_int, shift_quarter_not_int]

/-- Require a value of the shift, not an integer shift. -/
def rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift : CalculusRule :=
  { rubi01_02_03_03Rule052TwoBinomialPowersRewritingCorrected with
    id := "integration.rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:44"
    conditions := [.eq (.var "n2") (.app2 .mul (.int (-2)) (.var "mn")),
    .defined (.fn "k" (.args [(.var "q")])),
    .nint (.var "q"),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift.heads := rubi01_02_03_03Rule052TwoBinomialPowersRewritingCorrected.heads

theorem rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift.heads rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift.heads, rubi01_02_03_03Rule052TwoBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift, rubi01_02_03_03Rule052TwoBinomialPowersRewritingCorrected, ConditionHoldsWithPowers, Expr.args, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [q] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3⟩ := hc
  subst c0
  refine ⟨Real.exp ((q) * Real.log (e)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, mn = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-2) * mn = κ := by assumption
  have m0n : x ^ mn ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ ((-2) * mn) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-2) * mn) m0 m0 (-2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  obtain ⟨q1, q1e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := (-1) * mn) m0 m0 (-1) (0) (0) (by push_cast; ring)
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
    exact ((Real.log_mul c3 (mul_ne_zero (rpow_ne_zero_of_defined m0) v2)).trans (congrArg₂ (· + ·) rfl ((Real.log_mul (rpow_ne_zero_of_defined m0) v2).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m0).trans (congrArg ((mn) * ·) rfl)) rfl))))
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
      | linear_combination ((a + c * x ^ ((-2) * mn)) ^ p) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((a + c * x ^ ((-2) * mn)) ^ p) * core)
      | (rw [← core]; ring)

/-- The source has a value with a shift of one quarter. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation shiftSample
    let P := PowerExtension.realWithHeads shiftSample
    let env := shiftSampleEnv 1
    AllConditionsHold I P env rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift.conditions ∧
      TermIsDefined I P env rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift.body ∧
      ¬ AllConditionsHold I P env rubi01_02_03_03Rule052TwoBinomialPowersRewritingCorrected.conditions := by
  norm_num [rubi01_02_03_03Rule052TwoBinomialPowersRewritingWithDefinedRealShift, rubi01_02_03_03Rule052TwoBinomialPowersRewritingCorrected, shiftSample, shiftSampleEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_zero, Real.rpow_natCast, Real.rpow_neg_one, String.reduceEq, intValue?_eq_some_iff,
    shift_half_not_int, shift_quarter_not_int]

end OSR.Rubi
