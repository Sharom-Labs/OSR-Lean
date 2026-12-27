module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Removing a squared binomial from a real power at arbitrary order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The square contributes a positive factor; the scalar power keeps its own sign. -/
def rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingWithArbitraryRealOrder : CalculusRule :=
  { rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingCorrected with
    id := "integration.rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingWithArbitraryRealOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:1"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)] }

theorem rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingWithArbitraryRealOrder_holds_real : rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingWithArbitraryRealOrder.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingWithArbitraryRealOrder, rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c4, c5⟩ := hc
  subst c0
  refine ⟨(c * (e ^ 2)⁻¹) ^ p, .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have w3 : d + e * x ^ n ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = c * (e ^ 2)⁻¹ * (d + e * x ^ n) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c5))]; linear_combination c1
    have hv1 : b = ((-2) * c * d) / ((-1) * e) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c4))]; linear_combination c2 - (0) * hv0
    rw [hv0, hv1]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have hSquare : 0 < (d + e * x ^ n) ^ 2 := sq_pos_of_ne_zero w3
  have hQ : RealPowerIsDefined ((d + e * x ^ n) ^ 2 * (c * (e ^ 2)⁻¹)) p := by
    rw [mul_comm, ← e0]
    assumption
  have core : (c * (e ^ 2)⁻¹) ^ p * |d + e * x ^ n| ^ (2 * p) =
      (a + b * x ^ n + c * x ^ (2 * n)) ^ p := by
    have h := (hQ.const_mul (.inr hSquare)).2
    rw [show (d + e * x ^ n) ^ 2 * (c * (e ^ 2)⁻¹) =
      a + b * x ^ n + c * x ^ (2 * n) by rw [mul_comm, ← e0]] at h
    rw [Real.rpow_mul (abs_nonneg (d + e * x ^ n)), Real.rpow_two, sq_abs]
    exact (h.trans (mul_comm _ _)).symm
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | trivial
      | exact abs_nonneg _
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
      | exact .inl (ax (by first | assumption | simp [*]))
      | exact .inr ⟨by first | assumption | simp [*], by assumption⟩
      | (show _ ≠ (0 : ℝ); positivity)
      | (simp [*]; done)
      | (intro h0; simp only [h0, mul_zero, zero_mul, inv_zero, eq_self, not_true_eq_false] at *)
  · have hv := (Real.rpow_pos_of_pos (abs_pos.2 w3) (2 * p)).ne'
    rw [← core, mul_assoc, mul_inv_cancel₀ hv, mul_one]
  · rw [← core]
    ring

/-- An integral power of a negative square multiple is defined over the reals. -/
example :
    let env : String → ℝ := fun key =>
      if key = "n" ∨ key = "n2" then 0 else if key = "b" then -2
      else if key = "a" ∨ key = "c" then -1 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingWithArbitraryRealOrder.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingWithArbitraryRealOrder.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingCorrected.conditions := by
  norm_num [rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingWithArbitraryRealOrder, rubi01_02_03_03Version4_16Rule001BinomialPowerTimesTrinomialPowerRewritingCorrected, AllConditionsHold,
    ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real, PowerExtension.real,
    Real.rpow_zero, Real.rpow_natCast, String.reduceEq]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
