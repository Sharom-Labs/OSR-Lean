module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Heads.Polynomial
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-!
# Absolute-value splitting with a defined order

The factor uses the logarithm of the magnitude of each nonzero base. The source power is
nonintegral, so its real base is positive; the split order itself need not be an integer.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The absolute-value split allows every defined split order. -/
def rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrectedWithDefinedSplitOrder : CalculusRule :=
  { rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrected with
    id := "integration.rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrectedWithDefinedSplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:5"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .nint (.var "p"),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrectedWithDefinedSplitOrder.heads : List HeadSemantics :=
  rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrected.heads

theorem rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrectedWithDefinedSplitOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrectedWithDefinedSplitOrder.heads
      rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrectedWithDefinedSplitOrder .real := by
  refine ⟨?_, fun E _ => ?_⟩
  · simp [AllHeadsHaveMeaning,
      rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrectedWithDefinedSplitOrder.heads,
      rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrected.heads, Heads.isPolynomial]
  case refine_2 =>
    refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
    simp only [rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrectedWithDefinedSplitOrder,
      rubi01_02_03_06Version4_16Rule005XPowerTimesPolynomialTimesTrinomialPowerRewritingCorrected,
      AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined,
      exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
      Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
      forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
      neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
    generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
    simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
    obtain ⟨c0, c1, c2, c3, c4⟩ := hc
    subst c0
    refine ⟨Real.exp (((-1) * p) * Real.log (4 * c)), .of_forall fun x hF => ?_⟩
    try casesm* _ ∧ _
    have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
    have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
    have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
    have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
    have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
    obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
    simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
    have hQ0 : 0 < a + b * x ^ n + c * x ^ (2 * n) :=
      RealRule.pos_of_not_int (p := p) c3 (by assumption)
    have e0 : a + b * x ^ n + c * x ^ (2 * n) = (4 * c)⁻¹ * (b + 2 * c * x ^ n) ^ 2 := by
      have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
        rw [eq_div_iff ((mul_ne_zero (by norm_num) c4))]; linear_combination c1
      rw [hv0]
      simp only [q0e]
      first | (field_simp; done) | (field_simp; ring)
    have v2 : b + 2 * c * x ^ n ≠ 0 := by
      intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
    have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = ((-Real.log (4 * c)) + (2 * Real.log (b + 2 * c * x ^ n))) := by
      rw [e0]
      exact ((Real.log_mul (inv_ne_zero (mul_ne_zero (by norm_num) c4)) (pow_ne_zero 2 v2)).trans (congrArg₂ (· + ·) ((Real.log_inv _).trans (congrArg Neg.neg rfl)) (log_pow_of_natCast_eq (n := 2) (c := 2) (by norm_num) rfl)))
    have k0 : 0 < 4 * c := inv_pos.1 ((pos_iff_pos_of_mul_pos (e0 ▸ hQ0)).2 (by positivity))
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
    · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    · have core : Real.exp (((-1) * p) * Real.log (4 * c)) * |b + 2 * c * x ^ n| ^ (2 * p) = (a + b * x ^ n + c * x ^ (2 * n)) ^ p := by
        simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v2, ← Real.exp_neg, ← Real.exp_add, l0]
        first | done | (congr 1; ring)
      first
        | linear_combination ((d * x) ^ m * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Pq" [x])) * core
        | (simp only [mul_inv] at core ⊢; linear_combination ((d * x) ^ m * ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "Pq" [x])) * core)
        | (rw [← core]; ring)

end OSR.Rubi
