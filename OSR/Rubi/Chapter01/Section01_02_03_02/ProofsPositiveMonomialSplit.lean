module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules009To039AndVersion4_16Rules004To007
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Splitting a real monomial when the source forces a positive coordinate -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- On a positive scale, a nonintegral source order can force positivity without a test on `k`. -/
def rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingWithPositiveMonomial : CalculusRule :=
  { rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingWithPositiveMonomial"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:28"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .gt (.var "d") (.int 0),
      .or (.nint (.var "m")) (.nint (.var "n")),
      .defined (.fn "k" (.args [(.var "m")]))] }

noncomputable def rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingWithPositiveMonomial.heads : List HeadSemantics :=
  rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.heads

private theorem positive_monomial_split {d x m k : ℝ} (hd : 0 < d) (hx : 0 < x) :
    d ^ k * (d * x) ^ (m + -k) * (x ^ (m + -k))⁻¹ = d ^ m := by
  rw [Real.mul_rpow hd.le hx.le, ← mul_assoc, ← Real.rpow_add hd]
  rw [show k + (m + -k) = m by ring]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx (m + -k))]

theorem rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingWithPositiveMonomial_holds_real :
    rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingWithPositiveMonomial.HoldsForAllExponentsWithHeads
      rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingWithPositiveMonomial.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingWithPositiveMonomial.heads,
    rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewritingWithPositiveMonomial,
    rubi01_02_03_02Rule039XPowerTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left,
    zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "mn" = mn, env "c" = c,
    env "n" = n, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, true_and, and_true] at hc ⊢
  obtain ⟨rfl, hd, hn, hk⟩ := hc
  change 0 < d at hd
  refine ⟨d ^ m, .of_forall fun x hF => ?_⟩
  obtain ⟨hDX, ⟨hNX, hX⟩, hQ⟩ := hF
  have hx : 0 < x := hn.elim
    (fun hm => (pos_iff_pos_of_mul_pos (RealRule.pos_of_not_int (p := m) hm hDX)).1 hd)
    (fun hn => RealRule.pos_of_not_int (p := n) hn hX)
  have hdx := mul_pos hd hx
  have hxk := ne_of_gt (Real.rpow_pos_of_pos hx (m + -k))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨.inl hx, ⟨hNX, hX⟩, hQ⟩
  · repeat' apply And.intro
    all_goals first | exact hk | exact Or.inl hd | exact Or.inl hdx | exact Or.inl hx | (simpa only [neg_mul, one_mul] using hxk)
  · simpa only [neg_mul, one_mul] using positive_monomial_split (m := m) (k := k) hd hx
  · rw [Real.mul_rpow hd.le hx.le]
    ring

end OSR.Rubi
