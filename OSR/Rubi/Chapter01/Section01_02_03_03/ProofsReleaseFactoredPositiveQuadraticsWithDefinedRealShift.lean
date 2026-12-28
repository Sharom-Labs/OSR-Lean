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
def rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift : CalculusRule :=
  { rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingCorrected with
    id := "integration.rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:13"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.heads := rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingCorrected.heads

theorem rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.heads rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.heads, rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift, rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingCorrected, ConditionHoldsWithPowers, Expr.args, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have w3 : d + e * x ^ n ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + b * x ^ n + c * x ^ (2 * n) :=
    RealRule.pos_of_not_int (p := p) c3 (by assumption)
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = (d + e * x ^ n) * (a * d⁻¹ + c * x ^ n * e⁻¹) := by
    have hv0 : a = (d * (b * e + (-1) * c * d)) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c5))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v4 : a * d⁻¹ + c * x ^ n * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = (Real.log (d + e * x ^ n) + Real.log (a * d⁻¹ + c * x ^ n * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w3 v4).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p) = (a + b * x ^ n + c * x ^ (2 * n)) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((d + e * x ^ n) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x ^ n) ^ q) * core)
      | (rw [← core]; ring)

/-- The source has a value with a shift of one quarter. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation shiftSample
    let P := PowerExtension.realWithHeads shiftSample
    let env := fun name => if name = "n" then 1 else if name = "n2" then 2 else if name = "x" then 1/2 else if name = "p" ∨ name = "q" then 1/2 else if name = "b" then 2 else 1
    AllConditionsHold I P env rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.conditions ∧
      TermIsDefined I P env rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift.body ∧
      ¬ AllConditionsHold I P env rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingCorrected.conditions := by
  norm_num [rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingWithDefinedRealShift, rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingCorrected, shiftSample, shiftSampleEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_zero, Real.rpow_natCast, Real.rpow_neg_one, String.reduceEq, intValue?_eq_some_iff,
    shift_half_not_int, shift_quarter_not_int]

/-- Require a value of the shift, not an integer shift. -/
def rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift : CalculusRule :=
  { rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingCorrected with
    id := "integration.rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:14"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift.heads := rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingCorrected.heads

theorem rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift.heads rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift.heads, rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift, rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingCorrected, ConditionHoldsWithPowers, Expr.args, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have w3 : d + e * x ^ n ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + c * x ^ (2 * n) :=
    RealRule.pos_of_not_int (p := p) c3 (by assumption)
  have e0 : a + c * x ^ (2 * n) = (d + e * x ^ n) * (a * d⁻¹ + c * x ^ n * e⁻¹) := by
    have hv0 : a = ((-1) * c * d ^ 2) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c5))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have v4 : a * d⁻¹ + c * x ^ n * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ (2 * n)) = (Real.log (d + e * x ^ n) + Real.log (a * d⁻¹ + c * x ^ n * e⁻¹)) := by
    rw [e0]
    exact ((Real.log_mul w3 v4).trans (congrArg₂ (· + ·) rfl rfl))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp (0) * (|d + e * x ^ n| ^ p * |a * d⁻¹ + c * x ^ n * e⁻¹| ^ p) = (a + c * x ^ (2 * n)) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w3, abs_rpow_eq_exp v4, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((d + e * x ^ n) ^ q) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x ^ n) ^ q) * core)
      | (rw [← core]; ring)

/-- The source has a value with a shift of one quarter. -/
example :
    let I := FieldInterpretation.real.withHeadInterpretation shiftSample
    let P := PowerExtension.realWithHeads shiftSample
    let env := fun name => if name = "n" then 1 else if name = "n2" then 2 else if name = "x" then 1/2 else if name = "p" ∨ name = "q" then 1/2 else if name = "c" then -1 else 1
    AllConditionsHold I P env rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift.conditions ∧
      TermIsDefined I P env rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift.body ∧
      ¬ AllConditionsHold I P env rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingCorrected.conditions := by
  norm_num [rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingWithDefinedRealShift, rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingCorrected, shiftSample, shiftSampleEnv,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    Real.rpow_zero, Real.rpow_natCast, Real.rpow_neg_one, String.reduceEq, intValue?_eq_some_iff,
    shift_half_not_int, shift_quarter_not_int]

end OSR.Rubi
