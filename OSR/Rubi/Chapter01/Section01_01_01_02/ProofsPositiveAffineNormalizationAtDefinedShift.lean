module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.Algebraic
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Defined shifts under positive normalization of a monomial

The scale is `-bc/d`. A defined nonintegral power of `b*x`
forces `b*x > 0`, and division by the positive scale gives the
positive normalized coordinate `-d*x/c`. No integrality of `k(m)` is needed.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem positive_monomial_split {d x m k : ℝ} (hd : 0 < d) (hx : 0 < x) :
    d ^ k * (d * x) ^ (m + -k) * (x ^ (m + -k))⁻¹ = d ^ m := by
  rw [Real.mul_rpow hd.le hx.le, ← mul_assoc, ← Real.rpow_add hd]
  rw [show k + (m + -k) = m by ring]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx (m + -k))]

/-- The source forces a positive coordinate, so the split order need only be defined. -/
def rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale : CalculusRule :=
  { rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting with
    id := "integration.rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale"
    offCutComplex := []
    legacyId := rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.legacyId
    conditions := [.ne (.var "c") (.int 0),
      .gt (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.pow (.var "d") (.int (-1)))) (.int 0),
      .nint (.var "m"),
      .defined (.fn "k" (.args [(.var "m")]))] }

noncomputable def rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale.heads : List HeadSemantics :=
  rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads

theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale_holds_real :
    rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale.HoldsForAllExponentsWithHeads
      rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale.heads,
    rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale,
    rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left,
    zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = ksplit at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, neg_mul, one_mul,
    true_and, and_true] at hc ⊢
  obtain ⟨hc0, ⟨hd0, hs⟩, horder, hk⟩ := hc
  let s : ℝ := -(b * c * d⁻¹)
  change 0 < s at hs
  refine ⟨s ^ m, .of_forall fun x hF => ?_⟩
  let v : ℝ := -(d * x * c⁻¹)
  have scale : s * v = b * x := by
    dsimp [s, v]
    field_simp
  have hu := RealRule.pos_of_not_int horder hF.1
  have hv : 0 < v := (pos_iff_pos_of_mul_pos (show 0 < s * v by rwa [scale])).1 hs
  have hsplit := ne_of_gt (Real.rpow_pos_of_pos hv (m + -ksplit))
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hc0 | exact Or.inl hv | exact hF.2
  · repeat' apply And.intro
    all_goals first | exact hd0 | exact hc0 | exact hk | exact Or.inl hs |
      exact Or.inl hu | exact Or.inl hv | exact hsplit
  · change s ^ ksplit * (b * x) ^ (m + -ksplit) * (v ^ (m + -ksplit))⁻¹ = s ^ m
    rw [← scale]
    exact positive_monomial_split hs hv
  · change (s ^ m * (v ^ m * (c + d * x) ^ n)) = (b * x) ^ m * (c + d * x) ^ n
    rw [← scale, Real.mul_rpow hs.le hv.le, mul_assoc]

/-- The new chart contains the original source point with a nonintegral split. -/
theorem rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "b" then 2 else if k = "c" then -1
      else if k = "m" then 1 / 3 else 1
    (∀ c ∈ rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale.conditions,
      ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2)
        rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale.body := by
  norm_num [rubi01_01_01_02Rule047XPowerTimesLinearPowerRewritingWithPositiveWrittenScale,
    rubi01_01_01_02Rule047XPowerTimesLinearPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, intValue?_eq_some_iff]
  exact fun j hj => not_intCast_of_not_dvd (𝕜 := ℝ) 1 3 (by norm_num) (by decide) ⟨j, hj⟩

end OSR.Rubi
