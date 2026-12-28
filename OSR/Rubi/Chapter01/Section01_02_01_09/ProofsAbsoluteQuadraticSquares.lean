module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-!
# Rubi section 1.2.1.9: absolute square factors at every source order
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The absolute factor applies to every order allowed by the source quadratic power. -/
def rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrectedAtEveryOrder : CalculusRule := { rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrected with
  id := "integration.rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrectedAtEveryOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q:5"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrectedAtEveryOrder.heads : List HeadSemantics := rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrected.heads

theorem rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrectedAtEveryOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrectedAtEveryOrder.heads rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrectedAtEveryOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrectedAtEveryOrder.heads, rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrected.heads, Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrectedAtEveryOrder, rubi01_02_01_09Rule005PolynomialTimesTwoQuadraticPowersRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e, env "f" = f, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c1, c0, c3⟩ := hc
  refine ⟨((4 * c)⁻¹) ^ p, .of_forall fun x hF => ?_⟩
  obtain ⟨hkdef, j, hj⟩ := c1
  casesm* _ ∧ _
  have e0 : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * (b + 2 * c * x) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have hQ : 0 < a + b * x + c * x ^ 2 ∨
      (a + b * x + c * x ^ 2) ≠ 0 ∧ ∃ j : ℤ, p = j := by assumption
  have hQ0 := ne_zero_of_rpow_defined hQ
  have ⟨v1, hpow⟩ := mul_sq_rpow_eq_mul_abs_rpow (e0 ▸ hQ)
  rw [← e0] at hpow
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  have hw := ax v1
  have hc4 : (4 : ℝ) * c ≠ 0 := mul_ne_zero (by norm_num) c3
  have hshift : 0 < a + b * x + c * x ^ 2 ∨
      (a + b * x + c * x ^ 2) ≠ 0 ∧ ∃ i : ℤ, p + (-1) * k = i := by
    rcases hQ with hpos | ⟨_, i, hi⟩
    · exact .inl hpos
    · refine .inr ⟨hQ0, i - j, ?_⟩
      push_cast
      rw [hi, hj]
      ring
  have hden : ((4 * c) ^ k * |b + 2 * c * x| ^ (2 * p + (-2) * k)) ≠ 0 := by
    rw [hj, Real.rpow_intCast]
    exact mul_ne_zero (zpow_ne_zero _ hc4) (Real.rpow_pos_of_pos hw _).ne'
  have hfac : (a + b * x + c * x ^ 2) ^ (p + (-1) * k) =
      ((4 * c)⁻¹) ^ p * ((4 * c) ^ k * |b + 2 * c * x| ^ (2 * p + (-2) * k)) := by
    rw [show p + (-1) * k = p - (j : ℝ) by rw [hj]; ring, Real.rpow_sub_intCast hQ0,
      hpow, hj, Real.rpow_intCast,
      show 2 * p + (-2) * (j : ℝ) = 2 * p - ((2 * j : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_sub_intCast hw.ne', e0, mul_zpow, inv_zpow,
      show ((b + 2 * c * x) ^ 2) ^ j = |b + 2 * c * x| ^ (2 * j : ℤ) by
        rw [zpow_mul, zpow_ofNat, sq_abs]]
    field_simp [hc4, v1, abs_ne_zero.mpr v1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hw
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hw | exact .inr ⟨hc4, j, hj⟩
  · rw [hfac, mul_inv_cancel_right₀ hden]
  · rw [hpow]
    ring


/-- The absolute factor applies to every order allowed by the source quadratic power. -/
def rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrectedAtEveryOrder : CalculusRule := { rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrectedAtEveryOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q:6"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrectedAtEveryOrder.heads : List HeadSemantics := rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrected.heads

theorem rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrectedAtEveryOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrectedAtEveryOrder.heads rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrectedAtEveryOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrectedAtEveryOrder.heads, rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrected.heads, Heads.isPolynomial], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrectedAtEveryOrder, rubi01_02_01_09Rule006PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "f" = f, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c1, c0, c3⟩ := hc
  refine ⟨((4 * c)⁻¹) ^ p, .of_forall fun x hF => ?_⟩
  obtain ⟨hkdef, j, hj⟩ := c1
  casesm* _ ∧ _
  have e0 : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * (b + 2 * c * x) ^ 2 := by
    have hv0 : a = ((-1) * b ^ 2) / ((-4) * c) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have hQ : 0 < a + b * x + c * x ^ 2 ∨
      (a + b * x + c * x ^ 2) ≠ 0 ∧ ∃ j : ℤ, p = j := by assumption
  have hQ0 := ne_zero_of_rpow_defined hQ
  have ⟨v1, hpow⟩ := mul_sq_rpow_eq_mul_abs_rpow (e0 ▸ hQ)
  rw [← e0] at hpow
  have ax : ∀ {v : ℝ}, v ≠ 0 → 0 < |v| := abs_pos.2
  have hw := ax v1
  have hc4 : (4 : ℝ) * c ≠ 0 := mul_ne_zero (by norm_num) c3
  have hshift : 0 < a + b * x + c * x ^ 2 ∨
      (a + b * x + c * x ^ 2) ≠ 0 ∧ ∃ i : ℤ, p + (-1) * k = i := by
    rcases hQ with hpos | ⟨_, i, hi⟩
    · exact .inl hpos
    · refine .inr ⟨hQ0, i - j, ?_⟩
      push_cast
      rw [hi, hj]
      ring
  have hden : ((4 * c) ^ k * |b + 2 * c * x| ^ (2 * p + (-2) * k)) ≠ 0 := by
    rw [hj, Real.rpow_intCast]
    exact mul_ne_zero (zpow_ne_zero _ hc4) (Real.rpow_pos_of_pos hw _).ne'
  have hfac : (a + b * x + c * x ^ 2) ^ (p + (-1) * k) =
      ((4 * c)⁻¹) ^ p * ((4 * c) ^ k * |b + 2 * c * x| ^ (2 * p + (-2) * k)) := by
    rw [show p + (-1) * k = p - (j : ℝ) by rw [hj]; ring, Real.rpow_sub_intCast hQ0,
      hpow, hj, Real.rpow_intCast,
      show 2 * p + (-2) * (j : ℝ) = 2 * p - ((2 * j : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_sub_intCast hw.ne', e0, mul_zpow, inv_zpow,
      show ((b + 2 * c * x) ^ 2) ^ j = |b + 2 * c * x| ^ (2 * j : ℤ) by
        rw [zpow_mul, zpow_ofNat, sq_abs]]
    field_simp [hc4, v1, abs_ne_zero.mpr v1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hw
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hw | exact .inr ⟨hc4, j, hj⟩
  · rw [hfac, mul_inv_cancel_right₀ hden]
  · rw [hpow]
    ring


end OSR.Rubi
