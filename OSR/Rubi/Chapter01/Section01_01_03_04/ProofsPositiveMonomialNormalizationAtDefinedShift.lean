module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Real monomial splits on the positive source chart -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem positive_monomial_split {d x m k : ℝ} (hd : 0 < d) (hx : 0 < x) :
    d ^ k * (d * x) ^ (m + -k) * (x ^ (m + -k))⁻¹ = d ^ m := by
  rw [Real.mul_rpow hd.le hx.le, ← mul_assoc, ← Real.rpow_add hd]
  rw [show k + (m + -k) = m by ring]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx (m + -k))]

/-- The source forces a positive coordinate, so the split order need only be defined. -/
def rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial : CalculusRule :=
  { rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting with
    id := "integration.rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial"
    legacyId := rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting.legacyId
    conditions := [.gt (.var "e") (.int 0),
      .or (.nint (.var "m")) (.nint (.var "n")),
      .defined (.fn "k" (.args [(.var "m")]))] }

noncomputable def rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial.heads : List HeadSemantics :=
  rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting.heads

theorem rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial_holds_real :
    rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial.HoldsForAllExponentsWithHeads
      rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial.heads,
    rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial,
    rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left,
    zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "e" = e, env "m" = m, env "b" = b, env "n" = n,
    env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = ksplit at *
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


/-- The source forces a positive coordinate, so the split order need only be defined. -/
def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial : CalculusRule :=
  { rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial"
    legacyId := rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting.legacyId
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .gt (.var "e") (.int 0),
      .or (.nint (.var "m")) (.nint (.var "n")),
      .defined (.fn "k" (.args [(.var "m")]))] }

noncomputable def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.heads : List HeadSemantics :=
  rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial_holds_real :
    rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.HoldsForAllExponentsWithHeads
      rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.heads,
    rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial,
    rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left,
    zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b,
    env "n" = n, env "p" = p, env "c" = c, env "d" = d,
    env "mn" = mn, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = ksplit at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, true_and, and_true] at hc ⊢
  obtain ⟨rfl, hs, horder, hk⟩ := hc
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


/-- The source forces a positive coordinate, so the split order need only be defined. -/
def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial : CalculusRule :=
  { rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial"
    legacyId := rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting.legacyId
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .gt (.var "e") (.int 0),
      .or (.nint (.var "m")) (.nint (.var "n")),
      .defined (.fn "k" (.args [(.var "m")]))] }

noncomputable def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.heads : List HeadSemantics :=
  rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial_holds_real :
    rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.HoldsForAllExponentsWithHeads
      rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.heads,
    rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial,
    rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left,
    zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b,
    env "n" = n, env "p" = p, env "c" = c, env "d" = d,
    env "mn" = mn, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [m] = ksplit at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, true_and, and_true] at hc ⊢
  obtain ⟨rfl, hs, horder, hk⟩ := hc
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
theorem rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 4 else if s = "c" then 4 else if s = "e" then 4 else if s = "g" then 2 else if s = "mn" then -1 else if s = "n2" then 2 else if s = "m" then 1/2 else if s = "p" then 0 else if s = "q" then 0 else if s = "r" then 0 else 1
    (∀ c ∈ rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial.body := by
  norm_num [rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingWithPositiveMonomial, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, intValue?_eq_some_iff, Real.one_rpow, Real.rpow_natCast]
  all_goals exact one_half_ne_int

/-- A nonempty source chart for the wider rule. -/
theorem rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 4 else if s = "c" then 4 else if s = "e" then 4 else if s = "g" then 2 else if s = "mn" then -1 else if s = "n2" then 2 else if s = "m" then 1/2 else if s = "p" then 0 else if s = "q" then 0 else if s = "r" then 0 else 1
    (∀ c ∈ rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.body := by
  norm_num [rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, intValue?_eq_some_iff, Real.one_rpow, Real.rpow_natCast]
  all_goals exact one_half_ne_int

/-- A nonempty source chart for the wider rule. -/
theorem rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "a" then 4 else if s = "c" then 4 else if s = "e" then 4 else if s = "g" then 2 else if s = "mn" then -1 else if s = "n2" then 2 else if s = "m" then 1/2 else if s = "p" then 0 else if s = "q" then 0 else if s = "r" then 0 else 1
    (∀ c ∈ rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial.body := by
  norm_num [rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingWithPositiveMonomial, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, intValue?_eq_some_iff, Real.one_rpow, Real.rpow_natCast]
  all_goals exact one_half_ne_int

end OSR.Rubi
