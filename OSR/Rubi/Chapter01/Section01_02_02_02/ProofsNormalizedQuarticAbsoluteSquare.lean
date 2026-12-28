module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Absolute-value charts for scaled quartic squares -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Normalization keeps the sign of the constant square scale. -/
def
  rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := {
  rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:7"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

def rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem
  rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain_holds_real :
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

end OSR.Rubi
