module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.QuotientByRootForEveryExponent
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Reciprocal powers on the positive source chart

The rule keeps the source integrand, the transformed integrand,
and the written output fixed. The variant changes only the parameter
chart on which these expressions are compared.

A nonintegral real order forces the reciprocal source coordinate positive.
The reciprocal-power identity then holds without an integer order.

The instance checks that this chart contains a defined source point.
It does not provide any of the hypotheses of the main theorem.

In the proof, the scale relation is an identity of the two bases.
The domain argument is separate: rewriting that identity alone
would not justify distributing a principal power.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The reciprocal-power flip works without integral orders when the source forces x > 0. -/
def rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart : CalculusRule :=
  { rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewriting with
    id := "integration.rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart"
    legacyId := rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewriting.legacyId
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .nint (.var "n")] }

noncomputable def rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart.heads : List HeadSemantics := []

theorem rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart_holds_real :
    rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart.HoldsForAllExponentsWithHeads
      rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart,
    rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left,
    zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n,
    env "p" = p, env "c" = c, env "d" = d, env "mn" = mn,
    env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, true_and, and_true] at hc hF ⊢
  obtain ⟨rfl, hn⟩ := hc
  have hx : 0 < x := by
    apply RealRule.pos_of_not_int hn
    casesm* _ ∧ _
    assumption
  have hy := Real.rpow_pos_of_pos hx n
  have hy0 := hy.ne'
  simp only [neg_mul, one_mul, Real.rpow_neg hx.le] at hF ⊢
  have hA : 0 < a + b * x ^ n ∨ a + b * x ^ n ≠ 0 ∧ ∃ k : ℤ, p = k := by
    casesm* _ ∧ _
    assumption
  have hR : 0 < e + f * x ^ n ∨ e + f * x ^ n ≠ 0 ∧ ∃ k : ℤ, r = k := by
    casesm* _ ∧ _
    assumption
  have ea : (a + b * x ^ n) * (x ^ n)⁻¹ = b + a * (x ^ n)⁻¹ := by
    field_simp
    ring
  have er : (e + f * x ^ n) * (x ^ n)⁻¹ = f + e * (x ^ n)⁻¹ := by
    field_simp
    ring
  obtain ⟨da,va⟩ := div_rpow_mul_rpow_of_pos hy hA
  obtain ⟨dr,vr⟩ := div_rpow_mul_rpow_of_pos hy hR
  rw [ea] at da va
  rw [er] at dr vr
  refine ⟨?_, ?_⟩
  · casesm* _ ∧ _
    repeat' apply And.intro
    all_goals first | assumption | exact Or.inl hx
  · rw [Real.rpow_add hx, Real.rpow_mul hx.le, Real.rpow_add hy, ← va, ← vr]
    ring


/-- A nonempty source chart for the wider rule. -/
theorem rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 2 else if s = "e" then 2 else if s = "g" then 2 else if s = "n" then 1/2 else if s = "mn" then -1/2 else if s = "n2" then 2 else if s = "m" then 0 else if s = "p" then 1/2 else if s = "q" then 0 else if s = "r" then 1/2 else if s = "mn2" then -1 else 1
    (∀ c ∈ rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart.body := by
  norm_num [rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewritingOnPositiveSourceChart, rubi01_01_03_06Rule034XPowerTimesThreeBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, intValue?_eq_some_iff, Real.one_rpow, Real.rpow_natCast]
  all_goals exact one_half_ne_int

end OSR.Rubi
