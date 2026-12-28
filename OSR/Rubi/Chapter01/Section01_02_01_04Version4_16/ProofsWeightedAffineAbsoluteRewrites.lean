module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Absolute factors of weighted quadratic powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed absolute factors determine the real domain of this rewrite. -/
def rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrectedAtEveryOrder : CalculusRule := { rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrected with
  id := "integration.rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrectedAtEveryOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:2"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

def rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrectedAtEveryOrder.heads : List HeadSemantics := []

theorem rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrectedAtEveryOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrectedAtEveryOrder.heads rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrectedAtEveryOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrectedAtEveryOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrectedAtEveryOrder, rubi01_02_01_04Version4_16Rule002TwoLinearPowersTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨⟨_, j, hj⟩, c0, hc⟩ := hc
  refine ⟨(c⁻¹) ^ p, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  set Q := a + b * x + c * x ^ 2
  set W := b * 2⁻¹ + c * x
  have hQ : 0 < Q ∨ (Q ≠ 0 ∧ ∃ i : ℤ, p = i) := by assumption
  have hQ0 := ne_zero_of_rpow_defined hQ
  have e0 : Q = c⁻¹ * W ^ 2 := by
    dsimp [Q, W]
    field_simp
    linear_combination -c0
  have ⟨w0, hpow⟩ := mul_sq_rpow_eq_mul_abs_rpow (e0 ▸ hQ)
  rw [← e0] at hpow
  have hw : 0 < |W| := abs_pos.2 w0
  have hshift : 0 < Q ∨ (Q ≠ 0 ∧ ∃ i : ℤ, p + (-1) * k = i) := by
    rcases hQ with hp | ⟨_, i, hi⟩
    · exact .inl hp
    · refine .inr ⟨hQ0, i - j, ?_⟩
      push_cast
      rw [hi, hj]
      ring
  have hfac := (mul_sq_rpow_eq_mul_abs_rpow (e0 ▸ hshift)).2
  rw [← e0, show p + (-1) * k = p - (j : ℝ) by rw [hj]; ring,
    Real.rpow_sub_intCast (inv_ne_zero hc), inv_zpow] at hfac
  have ha : c ^ k ≠ 0 := by rw [hj, Real.rpow_intCast]; exact zpow_ne_zero _ hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hw
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hw | exact .inr ⟨hc, j, hj⟩ | exact (Real.rpow_pos_of_pos hw _).ne' | exact mul_ne_zero ha (Real.rpow_pos_of_pos hw _).ne'
  · rw [show p + -1 * k = p - (j : ℝ) by rw [hj]; ring, hfac, hj, Real.rpow_intCast,
      show 2 * p + -2 * (j : ℝ) = 2 * (p - (j : ℝ)) by ring]
    field_simp
  · rw [hpow]
    ring


/-- The printed absolute factors determine the real domain of this rewrite. -/
def rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewritingCorrectedOnAbsolutePowerDomain : CalculusRule := { rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewritingCorrected with
  id := "integration.rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewritingCorrectedOnAbsolutePowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:43"
  conditions := [.or (.nint (.var "p")) (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))))] }

theorem rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewritingCorrectedOnAbsolutePowerDomain_holds_real : rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewritingCorrectedOnAbsolutePowerDomain.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewritingCorrectedOnAbsolutePowerDomain, rubi01_02_01_04Version4_16Rule043XPowerTimesLinearPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "b" = b, env "c" = c, env "p" = p at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc ⊢
  refine ⟨1, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  set Q := b * x + c * x ^ 2
  have hQ : 0 < Q ∨ (Q ≠ 0 ∧ ∃ i : ℤ, p = i) := by assumption
  have hQ0 := ne_zero_of_rpow_defined hQ
  have eq : Q = x * (b + c * x) := by dsimp [Q]; ring
  obtain ⟨hx, hW⟩ := mul_ne_zero_iff.1 (eq ▸ hQ0)
  have he : Q ^ p = |Q| ^ p := by
    rcases hQ with hQ | ⟨_, i, hi⟩
    · rw [abs_of_pos hQ]
    · rcases hc with hn | ⟨j, hj⟩
      · exact False.elim (hn ⟨i, hi⟩)
      · have hp : p = ((2 * j : ℤ) : ℝ) := by push_cast; linear_combination 2 * hj
        rw [hp, Real.rpow_intCast, Real.rpow_intCast, zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, sq_abs]
  have he' : Q ^ p = |x| ^ p * |b + c * x| ^ p := he.trans (by rw [eq, abs_mul_rpow])
  have h1 := abs_pos.2 hx
  have h2 := abs_pos.2 hW
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl h1 | exact .inl h2
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl h1 | exact .inl h2 | exact mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne'
  · rw [he', mul_inv_cancel₀ (mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne')]
  · rw [he']
    ring


/-- The printed absolute factors determine the real domain of this rewrite. -/
def rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart : CalculusRule := { rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrected with
  id := "integration.rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:45"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.fn "k" (.args [(.var "p")]))),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

def rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart.heads : List HeadSemantics := []

theorem rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart.heads rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrectedWithDefinedIntegerPart, rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  have hkdef := c1.elim And.left And.left
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have w2 : d + e * x ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + b * x + c * x ^ 2 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    have hv0 : a = (d * (b * e + (-1) * c * d)) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c4))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : a * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x + c * x ^ 2) = (Real.log (d + e * x) + Real.log (a * d⁻¹ + c * x * e⁻¹)) := by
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
  · have core : Real.exp (0) * (|d + e * x| ^ p * |a * d⁻¹ + c * x * e⁻¹| ^ p) = (a + b * x + c * x ^ 2) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((d + e * x) ^ m * (f + g * x) ^ n) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x) ^ m * (f + g * x) ^ n) * core)
      | (rw [← core]; ring)

/-- The printed absolute factors determine the real domain of this rewrite. -/
def rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrectedWithDefinedIntegerPart : CalculusRule := { rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrectedWithDefinedIntegerPart"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:46"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.fn "k" (.args [(.var "p")]))),
    .nint (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

def rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrectedWithDefinedIntegerPart.heads : List HeadSemantics := []

theorem rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrectedWithDefinedIntegerPart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrectedWithDefinedIntegerPart.heads rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrectedWithDefinedIntegerPart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrectedWithDefinedIntegerPart.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrectedWithDefinedIntegerPart, rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, c2, c3, c4⟩ := hc
  have hkdef := c1.elim And.left And.left
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have w2 : d + e * x ≠ 0 := ne_zero_of_rpow_defined (by assumption)
  have hQ0 : 0 < a + c * x ^ 2 :=
    RealRule.pos_of_not_int (p := p) c2 (by assumption)
  have e0 : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    have hv0 : a = ((-1) * c * d ^ 2) / (e ^ 2) := by
      rw [eq_div_iff ((pow_ne_zero 2 c4))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  have v3 : a * d⁻¹ + c * x * e⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + c * x ^ 2) = (Real.log (d + e * x) + Real.log (a * d⁻¹ + c * x * e⁻¹)) := by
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
  · have core : Real.exp (0) * (|d + e * x| ^ p * |a * d⁻¹ + c * x * e⁻¹| ^ p) = (a + c * x ^ 2) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, abs_rpow_eq_exp w2, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((d + e * x) ^ m * (f + g * x) ^ n) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d + e * x) ^ m * (f + g * x) ^ n) * core)
      | (rw [← core]; ring)

end OSR.Rubi
