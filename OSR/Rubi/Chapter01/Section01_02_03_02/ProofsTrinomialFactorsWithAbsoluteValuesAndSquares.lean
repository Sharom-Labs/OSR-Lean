module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules009To039AndVersion4_16Rules004To007
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Constant factors from real absolute values and squares -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Preserve the written factor while allowing every order covered by its real-power domain. -/
def rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit : CalculusRule :=
  { rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrected with
    id := "integration.rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:27"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .defined (.fn "k" (.args [(.var "p")])),
      .nint (.var "p")] }

noncomputable def rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit.heads : List HeadSemantics :=
  rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrected.heads

theorem rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit.heads rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit.heads, rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrectedWithArbitrarySplit, rubi01_02_03_02Rule038XPowerTimesPowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "mn" = mn, env "c" = c, env "n" = n, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, hk, c2⟩ := hc
  subst c0
  refine ⟨Real.exp (0), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, m = κ := by assumption
  have m2 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, (-1) * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ m ≠ 0 := rpow_ne_zero_of_defined m1
  have m2n : x ^ ((-1) * n) ≠ 0 := rpow_ne_zero_of_defined m2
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
    exact ((Real.log_mul (rpow_ne_zero_of_defined m2) v1).trans (congrArg₂ (· + ·) ((log_rpow_of_defined m2).trans (congrArg (((-1) * n) * ·) rfl)) rfl))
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
      | linear_combination (x ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination (x ^ m) * core)
      | (rw [← core]; ring)


/-- Preserve the written factor while allowing every order covered by its real-power domain. -/
def rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrectedWithPositiveQuadratic : CalculusRule :=
  { rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrected with
    id := "integration.rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrectedWithPositiveQuadratic"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:5"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .defined (.fn "k" (.args [(.var "p")])),
      .or (.nint (.var "p")) (.gt (.var "a") (.int 0)),
      .ne (.var "b") (.int 0)] }

noncomputable def rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrectedWithPositiveQuadratic.heads : List HeadSemantics :=
  rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrected.heads

theorem rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrectedWithPositiveQuadratic_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrectedWithPositiveQuadratic.heads rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrectedWithPositiveQuadratic .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrectedWithPositiveQuadratic.heads, rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrectedWithPositiveQuadratic, rubi01_02_03_02Version4_16Rule005XPowerTimesTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨c0, c1, hk, c3, c5⟩ := hc
  subst c0
  refine ⟨Real.exp ((p) * Real.log (a)), .of_forall fun x hF => ?_⟩
  try casesm* _ ∧ _
  have m0 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, n = κ := by assumption
  have m1 : 0 < x ∨ x ≠ 0 ∧ ∃ κ : ℤ, 2 * n = κ := by assumption
  have m0n : x ^ n ≠ 0 := rpow_ne_zero_of_defined m0
  have m1n : x ^ (2 * n) ≠ 0 := rpow_ne_zero_of_defined m1
  have hx : x ≠ 0 := ne_zero_of_rpow_defined m0
  obtain ⟨q0, q0e⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2 * n) m0 m0 (2) (0) (0) (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at q0e
  have c4 : a ≠ 0 := by
    intro ha
    have hb : b ^ 2 = 0 := by simpa [ha] using c1
    exact pow_ne_zero 2 c5 hb
  have hQdef : PowerExtension.real.powDefined (a + b * x ^ n + c * x ^ (2 * n)) p := by assumption
  have e0 : a + b * x ^ n + c * x ^ (2 * n) = a * (1 + 2 * c * x ^ n * b⁻¹) ^ 2 := by
    have hv0 : c = ((-1) * b ^ 2) / ((-4) * a) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c4))]; linear_combination c1
    rw [hv0]
    simp only [q0e]
    first | (field_simp; done) | (field_simp; ring)
  have hQ0 : 0 < a + b * x ^ n + c * x ^ (2 * n) := by
    rcases c3 with hp | ha
    · exact RealRule.pos_of_not_int (p := p) hp hQdef
    · have h0 := ne_zero_of_rpow_defined hQdef
      rw [e0] at h0 ⊢
      exact lt_of_le_of_ne (mul_nonneg ha.le (sq_nonneg _)) (Ne.symm h0)
  have v3 : 1 + 2 * c * x ^ n * b⁻¹ ≠ 0 := by
    intro h0; have h1 := hQ0.ne'; rw [e0] at h1; first | (simp [h0] at h1; done) | (rw [h0] at h1; simp at h1)
  have l0 : Real.log (a + b * x ^ n + c * x ^ (2 * n)) = (Real.log (a) + (2 * Real.log (1 + 2 * c * x ^ n * b⁻¹))) := by
    rw [e0]
    exact ((Real.log_mul c4 (pow_ne_zero 2 v3)).trans (congrArg₂ (· + ·) rfl (log_pow_of_natCast_eq (n := 2) (c := 2) (by norm_num) rfl)))
  have k0 : 0 < a := ((pos_iff_pos_of_mul_pos (e0 ▸ hQ0)).2 (by positivity))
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
  · simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
    first | done | (congr 1; ring)
  · have core : Real.exp ((p) * Real.log (a)) * |1 + 2 * c * x ^ n * b⁻¹| ^ (2 * p) = (a + b * x ^ n + c * x ^ (2 * n)) ^ p := by
      simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hQ0, Real.rpow_def_of_pos k0, abs_rpow_eq_exp v3, ← Real.exp_neg, ← Real.exp_add, l0]
      first | done | (congr 1; ring)
    first
      | linear_combination ((d * x) ^ m) * core
      | (simp only [mul_inv] at core ⊢; linear_combination ((d * x) ^ m) * core)
      | (rw [← core]; ring)


/-- Preserve the written factor while allowing every order covered by its real-power domain. -/
def rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder : CalculusRule :=
  { rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:4"
    conditions := [.int (.fn "k" (.args [(.var "p")])),
      .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder.heads : List HeadSemantics :=
  rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewriting.heads

private theorem rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder.conditions rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder.body rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder.result
      rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder] at hc hF ⊢
  slope_values [rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨hk, rfl, hc⟩ := hc
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have hx0 := L.pow.ne_zero _ _ hx
  have hx4 := L.pow_sub_one (p := n) hx0
  have hx5 := L.pow_sub_one (p := 2 * n) hx0
  have e : c * ((a + (b * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) =
      (((b * (2)⁻¹) + (c * P.pow (x) (n)))) ^ 2 := by grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ :=
    L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) (by grind) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder.heads rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder.heads, rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder.heads rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder.heads, rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_02Version4_16Rule004XPowerTimesTrinomialPowerRewritingWithIntegralDoubledOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
