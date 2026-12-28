module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # A normalized quartic square at every real source order

For `Q = a + b*x² + c*x⁴`, the balance `b² = 4*a*c` and the written divisor
`b ≠ 0` give

    Q = a*W²,   W = 1 + 2*c*x²/b.

In particular `a ≠ 0` follows from the balance; there is no separate test
on the constant coefficient. A source point has `Q ≠ 0`, so `W ≠ 0` there
and the absolute value in the printed residual power is strictly positive.

If `Q > 0`, the identity forces `a > 0` and the positive-base power laws
apply at every real order. Otherwise the source-domain test already makes
`p` integral, allowing a negative `a`. The written `k(p)` is an integer,
so in this case `p-k(p)` is also integral. Consequently both power orders
use the same square identity without a positivity test on `a`.

The common factor is `a^p`. The proof checks this against the original
printed quotient, whose numerator uses `a^k(p)*Q^(p-k(p))`, rather than
replacing an ill-defined denominator with a simplification. This is why
zeroes of `W` are excluded by the source instead of being assigned a value
by cancelling the quotient.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The normalized absolute square applies also at integral source orders. -/
def rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrectedAtEveryOrder : CalculusRule := { rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrectedAtEveryOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:2"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrectedAtEveryOrder.heads : List HeadSemantics := rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrected.heads

theorem rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrectedAtEveryOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrectedAtEveryOrder.heads rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrectedAtEveryOrder .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrectedAtEveryOrder.heads, rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrected.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrectedAtEveryOrder, rubi01_02_02_01Version4_16Rule002QuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs, withHeadInterpretation_abs_defined, root_two_eq_sqrt_withHeadInterpretation, root_two_defined_iff_nonneg_withHeadInterpretation, true_and, and_true] at hc ⊢
  obtain ⟨⟨_, j, hj⟩, c0, c4⟩ := hc
  have c3 : a ≠ 0 := by
    rintro rfl
    simp [c4] at c0
  refine ⟨a ^ p, .of_forall fun x hF => ?_⟩
  set Q := a + b * x ^ 2 + c * x ^ 4
  set W := 1 + 2 * c * x ^ 2 * b⁻¹
  have hQ : 0 < Q ∨ (Q ≠ 0 ∧ ∃ i : ℤ, p = i) := by assumption
  have hQ0 := ne_zero_of_rpow_defined hQ
  have e0 : a + b * x ^ 2 + c * x ^ 4 = a * (1 + 2 * c * x ^ 2 * b⁻¹) ^ 2 := by
    have hv0 : c = ((-1) * b ^ 2) / ((-4) * a) := by
      rw [eq_div_iff ((mul_ne_zero (by norm_num) c3))]; linear_combination c0
    rw [hv0]
    first | (field_simp; done) | (field_simp; ring)
  change Q = a * W ^ 2 at e0
  have ⟨w0, hpow⟩ := mul_sq_rpow_eq_mul_abs_rpow (e0 ▸ hQ)
  rw [← e0] at hpow
  have hw : 0 < |W| := abs_pos.2 w0
  have hshift : 0 < Q ∨ (Q ≠ 0 ∧ ∃ i : ℤ, p + (-1) * k = i) := by
    rcases hQ with hpos | ⟨_, i, hi⟩
    · exact .inl hpos
    · refine .inr ⟨hQ0, i - j, ?_⟩
      push_cast
      rw [hi, hj]
      ring
  have hfac := (mul_sq_rpow_eq_mul_abs_rpow (e0 ▸ hshift)).2
  rw [← e0, show p + (-1) * k = p - (j : ℝ) by rw [hj]; ring,
    Real.rpow_sub_intCast c3] at hfac
  have ha' : a ^ k = a ^ j := by rw [hj, Real.rpow_intCast]
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hw
  · repeat' apply And.intro
    all_goals first | assumption | exact .inl hw | exact .inr ⟨c3, j, hj⟩ | exact (Real.rpow_pos_of_pos hw _).ne'
  · change a ^ k * Q ^ (p + -1 * k) * (|W| ^ (2 * p + -2 * k))⁻¹ = a ^ p
    rw [show p + -1 * k = p - (j : ℝ) by rw [hj]; ring, hfac, ha',
      show 2 * p + -2 * k = 2 * (p - (j : ℝ)) by rw [hj]; ring]
    field_simp
  · exact hpow.symm

end OSR.Rubi
