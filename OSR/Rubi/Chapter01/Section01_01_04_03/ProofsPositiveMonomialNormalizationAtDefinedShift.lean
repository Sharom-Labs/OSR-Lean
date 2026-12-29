module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedRules002To008
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Real monomial splits on the positive source chart

The rule keeps the source integrand, the transformed integrand,
and the written output fixed. The variant changes only the parameter
chart on which these expressions are compared.

The source powers force a positive coordinate.
A positive scale lets the split powers recombine for any defined auxiliary split order.

The instance checks that this chart contains a defined source point.
It does not provide any of the hypotheses of the main theorem.

In the proof, the scale relation is an identity of the two bases.
The domain argument is separate: rewriting that identity alone
would not justify distributing a principal power.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem positive_monomial_split {d x m k : ℝ} (hd : 0 < d) (hx : 0 < x) :
    d ^ k * (d * x) ^ (m + -k) * (x ^ (m + -k))⁻¹ = d ^ m := by
  rw [Real.mul_rpow hd.le hx.le, ← mul_assoc, ← Real.rpow_add hd]
  rw [show k + (m + -k) = m by ring]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx (m + -k))]

/-- The source forces a positive coordinate, so the split order need only be defined. -/
def rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial : CalculusRule :=
  { rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting with
    id := "integration.rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial"
    legacyId := rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.legacyId
    conditions := [.gt (.var "e") (.int 0),
      .or (.nint (.var "m")) (.nint (.var "n")),
      .defined (.fn "k1" (.args [(.var "m")]))] }

noncomputable def rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial.heads : List HeadSemantics :=
  rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads

theorem rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial_holds_real :
    rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial.HoldsForAllExponentsWithHeads
      rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial.heads,
    rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial,
    rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left,
    zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "j" = j,
    env "b" = b, env "k" = k, env "p" = p, env "c" = c,
    env "d" = d, env "n" = n, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k1" [m] = ksplit at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, true_and, and_true] at hc ⊢
  obtain ⟨hs, horder, hk⟩ := hc
  change 0 < e at hs
  refine ⟨e ^ m, .of_forall fun x hF => ?_⟩
  have hscaled := hF.1.1
  have hx : 0 < x := by
    obtain hm | hn := horder
    · exact (pos_iff_pos_of_mul_pos (RealRule.pos_of_not_int hm hscaled)).1 hs
    · apply RealRule.pos_of_not_int hn
      casesm* _ ∧ _
      assumption
  have hdx := mul_pos hs hx
  have hxk := ne_of_gt (Real.rpow_pos_of_pos hx (m + -ksplit))
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [neg_mul, one_mul] at hF ⊢
    casesm* _ ∧ _
    repeat' apply And.intro
    all_goals first | assumption | exact Or.inl hx
  · repeat' apply And.intro
    all_goals first | exact hk | exact Or.inl hs | exact Or.inl hdx | exact Or.inl hx |
      (simpa only [neg_mul, one_mul] using hxk)
  · simpa only [neg_mul, one_mul] using positive_monomial_split (m := m) (k := ksplit) hs hx
  · rw [Real.mul_rpow hs.le hx.le]
    ring

/-- A nonempty source chart for the wider rule. -/
theorem rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 4 else if s = "c" then 4 else if s = "e" then 4 else if s = "g" then 2 else if s = "mn" then -1 else if s = "n2" then 2 else if s = "m" then 1/2 else if s = "p" then 0 else if s = "q" then 0 else if s = "r" then 0 else 1
    (∀ c ∈ rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial.body := by
  norm_num [rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingWithPositiveMonomial, rubi01_01_04_03Rule008XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, intValue?_eq_some_iff, Real.one_rpow, Real.rpow_natCast]
  all_goals exact one_half_ne_int

end OSR.Rubi
