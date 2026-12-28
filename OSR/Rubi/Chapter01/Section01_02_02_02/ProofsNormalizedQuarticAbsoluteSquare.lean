module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRule017AndVersion4_16Rule006
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Absolute-value charts for scaled quartic squares -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Normalization keeps the sign of the constant square scale. -/
def rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:7"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

def rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain_holds_real :
  CalculusRule.HoldsForAllExponentsWithHeads
  rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads
  rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning,
    rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain,
    rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "m" = m,  env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true, pow_four_real] at hc ⊢
  obtain ⟨hdisc, hk0, hbranch, ha, hb⟩ := hc
  refine ⟨a ^ p, .of_forall fun x ⟨hU, hQ⟩ => ?_⟩
  let w := 1 + 2 * c * x ^ 2 * b⁻¹
  let Q := a + b * x ^ 2 + c * x ^ 4
  change 0 < Q ∨ Q ≠ 0 ∧ ∃ j : ℤ, p = j at hQ
  have hc : c = b ^ 2 / (4 * a) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) ha)]
    linear_combination -hdisc
  have eQ : Q = a * w ^ 2 := by
    dsimp [Q, w]
    rw [hc]
    field_simp
    ring
  obtain ⟨hw, hP⟩ := mul_sq_rpow_eq_mul_abs_rpow (eQ ▸ hQ)
  have hapos : 0 < Q → 0 < a := fun h => pos_of_mul_pos_left (eQ ▸ h) (sq_nonneg _)
  have hp : 0 < a ∨ a ≠ 0 ∧ ∃ j : ℤ, p = j := hQ.imp hapos (fun h => ⟨ha, h.2⟩)
  have hk : 0 < a ∨ a ≠ 0 ∧ ∃ j : ℤ, k = j := by
    rcases hp with hp | ⟨_, j, hj⟩
    · exact .inl hp
    · refine .inr ⟨ha, ?_⟩
      exact (hbranch.resolve_right (fun h => h ⟨j, hj⟩)).2
  let r := p + -1 * k
  have hQr : 0 < Q ∨ Q ≠ 0 ∧ ∃ j : ℤ, r = j := by
    rcases hQ with hQ | ⟨hQ, j, hj⟩
    · exact .inl hQ
    · obtain ⟨_, l, hl⟩ := hbranch.resolve_right (fun h => h ⟨j, hj⟩)
      have hl' := hl
      exact .inr ⟨hQ, j-l, by dsimp [r]; rw [hj, hl']; push_cast; ring⟩
  have hwp := abs_pos.2 hw
  have hr : 0 < a ∨ a ≠ 0 ∧ ∃ j : ℤ, r = j := hQr.imp hapos (fun h => ⟨ha, h.2⟩)
  have hpow : Q ^ p = a ^ p * |w| ^ (2*p) := by rw [eQ, hP]
  have hcoef : a ^ k * Q ^ r = a ^ p * |w| ^ (2*p + -2*k) := by
    obtain ⟨_, hR⟩ := mul_sq_rpow_eq_mul_abs_rpow (eQ ▸ hQr)
    have hsum := (rpow_add_of_defined hk hr).2
    rw [show k+r = p by dsimp [r]; ring] at hsum
    rw [eQ, hR, ← mul_assoc, ← hsum, show 2*r = 2*p + -2*k by dsimp [r]; ring]
  have hden := (Real.rpow_pos_of_pos hwp (2*p + -2*k)).ne'
  refine ⟨⟨hU, hb, .inl hwp⟩, ⟨⟨⟨hk0,hk⟩,hk0,hQr⟩, ⟨hb,hk0,.inl hwp⟩, hden⟩, ?_, ?_⟩
  · change a ^ k * Q ^ r * _ = _
    rw [hcoef, mul_assoc, mul_inv_cancel₀ hden, mul_one]
  · change _ = (d * x) ^ m * Q ^ p
    rw [hpow]; ring


/-- The integer doubled order preserves the written complex power branch. -/
def rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder : CalculusRule := { rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:6"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads : List HeadSemantics := rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.conditions rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.body rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.result
      rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp (config := {decide := true}) only [rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  have e : c * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (((b * (2)⁻¹) + (c * (x) ^ 2))) ^ 2 := by
      grind
  obtain ⟨u0, w0, h1, h2, h3, h4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (p := p) (K := K) (by grind) (by grind) (by grind) (by grind) e
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder.heads, rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => rubi01_02_02_02Version4_16Rule006XPowerTimesQuarticTrinomialPowerRewritingWithIntegralDoubledOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
