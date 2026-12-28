module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Absolute-value charts for quadratic powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The absolute-value factors remain defined for integral source orders. -/
def rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrected with
  id := "integration.rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:19"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .ne (.var "c") (.int 0)] }

def rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain.heads rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain, rubi01_02_01_02Version4_16Rule019LinearPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨hdisc, _hk, hbranch, hc0⟩ := hc
  refine ⟨(c ^ p)⁻¹, .of_forall fun x ⟨hU, hQ⟩ => ?_⟩
  let w := b * 2⁻¹ + c * x
  let Q := a + b * x + c * x ^ 2
  change 0 < Q ∨ Q ≠ 0 ∧ ∃ j : ℤ, p = j at hQ
  have eQ : Q = c⁻¹ * w ^ 2 := by
    dsimp [Q, w]
    field_simp
    linear_combination -hdisc
  obtain ⟨hw, hP⟩ := mul_sq_rpow_eq_mul_abs_rpow (eQ ▸ hQ)
  have hcpos : 0 < Q → 0 < c := fun h => inv_pos.1 (pos_of_mul_pos_left (eQ ▸ h) (sq_nonneg _))
  have hp : 0 < c ∨ c ≠ 0 ∧ ∃ j : ℤ, p = j := hQ.imp hcpos (fun h => ⟨hc0, h.2⟩)
  have hk : 0 < c ∨ c ≠ 0 ∧ ∃ j : ℤ, k = j := by
    rcases hp with hp | ⟨_, j, hj⟩
    · exact .inl hp
    · refine .inr ⟨hc0, ?_⟩
      obtain ⟨_, l, hl⟩ := hbranch.resolve_right (fun h => h ⟨j, hj⟩)
      exact ⟨l, hl⟩
  let r := p + -1 * k
  have hQr : 0 < Q ∨ Q ≠ 0 ∧ ∃ j : ℤ, r = j := by
    rcases hQ with hQ | ⟨hQ, j, hj⟩
    · exact .inl hQ
    · obtain ⟨_, l, hl⟩ := hbranch.resolve_right (fun h => h ⟨j, hj⟩)
      have hl' := hl
      exact .inr ⟨hQ, j-l, by dsimp [r]; rw [hj, hl']; push_cast; ring⟩
  have hwp := abs_pos.2 hw
  have hinv (y : ℝ) (hy : 0 < c ∨ c ≠ 0 ∧ ∃ j : ℤ, y = j) : c⁻¹ ^ y = (c ^ y)⁻¹ := by
    rcases hy with hy | ⟨_, j, rfl⟩
    · exact Real.inv_rpow hy.le _
    · rw [Real.rpow_intCast, Real.rpow_intCast, inv_zpow]
  have hr : 0 < c ∨ c ≠ 0 ∧ ∃ j : ℤ, r = j := hQr.imp hcpos (fun h => ⟨hc0, h.2⟩)
  have hden := mul_ne_zero (rpow_ne_zero_of_defined hk) (Real.rpow_pos_of_pos hwp (2*p + -2*k)).ne'
  have hpow : Q ^ p = (c ^ p)⁻¹ * |w| ^ (2*p) := by rw [eQ, hP, hinv p hp]
  have hcoef : Q ^ r = (c ^ p)⁻¹ * (c ^ k * |w| ^ (2*p + -2*k)) := by
    obtain ⟨_, hR⟩ := mul_sq_rpow_eq_mul_abs_rpow (eQ ▸ hQr)
    have hsum := (rpow_add_of_defined hr hk).2
    rw [show r+k = p by dsimp [r]; ring] at hsum
    rw [eQ, hR, hinv r hr, hsum, mul_inv, show 2*r = 2*p + -2*k by dsimp [r]; ring]
    field_simp [rpow_ne_zero_of_defined hk]
  refine ⟨⟨hU, .inl hwp⟩, ⟨⟨_hk,hQr⟩, ⟨⟨_hk,hk⟩, _hk,.inl hwp⟩, hden⟩, ?_, ?_⟩
  · change Q ^ r * _ = _
    rw [hcoef, mul_assoc, mul_inv_cancel₀ hden, mul_one]
  · change _ = (d + e * x) ^ m * Q ^ p
    rw [hpow]; ring


/-- The absolute-value factors remain defined for integral source orders. -/
def rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrected with
  id := "integration.rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:47"
  conditions := [] }

theorem rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain_holds_real : rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain.HoldsForAllExponents .real := by
  refine (InterpretationLaws.real).reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrectedOnRealPowerDomain, rubi01_02_01_02Version4_16Rule047XPowerTimesQuadraticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "b" = b, env "c" = c, env "p" = p at *
  simp only [Toolkit.real_pow_eq, real_pow_defined_iff, real_interpretation_abs_eq, real_abs_defined, Toolkit.real_root_two_eq, real_root_defined_two_iff, true_and, and_true] at hc hF ⊢
  let Q := fun x : ℝ => b * x + c * x ^ 2
  have eqQ (x : ℝ) : Q x = x * (b + c * x) := by dsimp [Q]; ring
  obtain ⟨K, hK⟩ := eventually_rpow_eq_const_mul_abs_rpow (q := Q)
    (t := t) (by dsimp [Q]; fun_prop) hF.self_of_nhds.2
  refine ⟨K, hK.mono fun x ⟨hQ, hpow⟩ hsrc => ?_⟩
  have hv : x * (b + c * x) ≠ 0 := eqQ x ▸ hQ
  have hpos₁ := abs_pos.2 (left_ne_zero_of_mul hv)
  have hpos₂ := abs_pos.2 (right_ne_zero_of_mul hv)
  have hmul : |Q x| ^ p = |x| ^ p * |b + c * x| ^ p := by
    rw [eqQ, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have hprod := mul_ne_zero (Real.rpow_pos_of_pos hpos₁ p).ne' (Real.rpow_pos_of_pos hpos₂ p).ne'
  have hval : (Q x) ^ p = K * (|x| ^ p * |b + c * x| ^ p) := hpow.trans (congrArg (K * ·) hmul)
  refine ⟨⟨⟨hsrc.1, .inl hpos₁⟩, .inl hpos₂⟩, ⟨hsrc.2, ⟨.inl hpos₁, .inl hpos₂⟩, hprod⟩, ?_, ?_⟩
  · change (Q x) ^ p * _ = K
    rw [hval, mul_assoc, mul_inv_cancel₀ hprod, mul_one]
  · change _ = (e * x) ^ m * (Q x) ^ p
    rw [hval]; ring


end OSR.Rubi
