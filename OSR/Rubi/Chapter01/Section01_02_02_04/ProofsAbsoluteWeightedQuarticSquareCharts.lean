module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Absolute-value charts for scaled quartic squares

The discriminant balance writes `Q = (b/2 + c*x²)²/c` with precisely the
printed divisor `c`. If `Q > 0`, this already implies `c > 0`; otherwise
source definedness forces integral `p`. In the latter case integral
`k(p)` also makes the shifted order integral. The absolute value of
`b/2 + c*x²` is positive throughout the source domain, so the written
quotient can be evaluated before cancellation. The monomial and the
other binomial power pass through unchanged.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:8"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .ne (.var "c") (.int 0)] }

def rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain_holds_real :
  CalculusRule.HoldsForAllExponentsWithHeads
  rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads
  rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning,
    rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain,
    rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "m" = m, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true, pow_four_real] at hc ⊢
  obtain ⟨hdisc, _hk, hbranch, hc0⟩ := hc
  refine ⟨(c ^ p)⁻¹, .of_forall fun x ⟨hU, hQ⟩ => ?_⟩
  let w := b * 2⁻¹ + c * x ^ 2
  let Q := a + b * x ^ 2 + c * x ^ 4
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
  · change _ = ((f * x) ^ m * (d + e * x ^ 2) ^ q) * Q ^ p
    rw [hpow]; ring

end OSR.Rubi
