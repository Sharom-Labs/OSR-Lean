module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedAbsoluteValues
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

def rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:6"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .ne (.var "c") (.int 0)] }

def rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain, rubi01_02_02_03Version4_16Rule006QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "q" = q,  env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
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
  · change _ = (d + e * x ^ 2) ^ q * Q ^ p
    rw [hpow]; ring

/-- A defined source supplies the nonzero slope needed for the shared square. -/
def rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:5"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "c") (.int 0)] }

def rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain, rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "e" = e, env "q" = q,  env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true, pow_four_real] at hc ⊢
  obtain ⟨hdisc, hbal, hc⟩ := hc
  let κ := c * (e ^ 2)⁻¹
  refine ⟨κ ^ p, .of_forall fun x ⟨hU, hQ⟩ => ?_⟩
  let U := d + e * x ^ 2
  let Q := a + b * x ^ 2 + c * x ^ 4
  have he : e ≠ 0 := by
    intro he
    have hd : d = 0 := by
      simp [he, mul_assoc, hc] at hbal
      exact hbal
    exact ne_zero_of_rpow_defined hU (by simp [hd,he])
  have hb : b = 2 * c * d / e := by rw [eq_div_iff he]; linear_combination -hbal
  have ha : a = c * d ^ 2 / e ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 he)]
    have hc' : 4 * c ≠ 0 := mul_ne_zero (by norm_num) hc
    apply mul_left_cancel₀ hc'
    linear_combination -e ^ 2 * hdisc - (b * e + 2 * c * d) * hbal
  have eQ : Q = κ * U ^ 2 := by
    dsimp [Q, κ, U]
    rw [ha,hb]
    field_simp
    ring
  change 0 < Q ∨ Q ≠ 0 ∧ ∃ j : ℤ, p = j at hQ
  obtain ⟨hu, hv⟩ := mul_sq_rpow_eq_mul_abs_rpow (eQ ▸ hQ)
  have hup := abs_pos.2 hu
  have hn := (Real.rpow_pos_of_pos hup (2*p)).ne'
  refine ⟨⟨hU,.inl hup⟩, ⟨hQ,.inl hup,hn⟩, ?_, ?_⟩
  · change Q ^ p * _ = κ ^ p
    rw [eQ,hv,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  · change _ = U ^ q * Q ^ p
    rw [eQ,hv]; ring


end OSR.Rubi
