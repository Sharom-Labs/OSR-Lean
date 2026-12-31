module

public import OSR.RubiExtension.Chapter01.Section01_02_02_03.ConicRules
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.SignedSimplePoleRule
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.Factor
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.RubiExtension.Trinomials

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Every regular real source point of a genuine, split biquadratic can
use exactly one literal sign chart, without assuming an integral order. -/
theorem split_biquadratic_normalizes_real (E : HeadInterpretation ℝ)
    (G : Expr) (names : List String) (sectionId : String) (env : String → ℝ) (t : ℝ)
    (hc : env "c" ≠ 0) (hΔ : 0 ≤ -(4 * env "a" * env "c"))
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined
      (Written.positiveEvenFor G names sectionId) (Function.update env "x" v)
      (Written.mul G (Written.pwr Written.evenQuartic))) :
    ∃! positive : Bool, (CoverageReading.real E).AppliesAt
      (if positive then Written.positiveEvenFor G names sectionId
        else Written.negativeEvenFor G names sectionId) env t := by
  have hdisc : 4 * env "a" * env "c" < 0 ∨ env "a" = 0 ∨ env "c" = 0 := by
    rcases lt_or_eq_of_le (neg_nonneg.mp hΔ) with hn | hz
    · exact .inl hn
    · simpa [mul_eq_zero] using Or.inr (a := 4 * env "a" * env "c" < 0) hz
  have h₁ : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) G := h.mono fun _ hv => hv.1
  have h₂ : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) (Written.pwr Written.evenQuartic) :=
    h.mono fun _ hv => hv.2
  let selected (positive : Bool) := if positive then Written.positiveEvenFor G names sectionId
    else Written.negativeEvenFor G names sectionId
  have hcases (positive : Bool) : (CoverageReading.real E).AppliesAt (selected positive) env t ↔
      (if positive then 0 < env "c" else env "c" < 0) := by
    cases positive <;>
      simp [selected, CoverageReading.AppliesAt, Written.positiveEvenFor, Written.negativeEvenFor, Written.written,
        CoverageReading.real, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, DefinedWithPowers,
        evalWithPowers, Written.c, Written.evenDiscr, Written.a, Written.mul, Written.neg,
        undefinedOnBranchCutsOf, undefinedAtZerosOf, realWithHeads_lt, hdisc, h₁, h₂]
  change ∃! positive : Bool, (CoverageReading.real E).AppliesAt (selected positive) env t
  simp_rw [hcases]
  rcases lt_or_gt_of_ne hc with hn | hp
  · exact ⟨false, hn, fun b hb => by cases b <;> simp_all [not_lt_of_gt hn]⟩
  · exact ⟨true, hp, fun b hb => by cases b <;> simp_all [not_lt_of_gt hp]⟩

/-- A split nonliteral quartic can use the ordinary signed factors when the
leading coefficient is negative or the upper intercept is nonnegative. At
integral order the sign chart is unnecessary. Otherwise the absolute-value
factor rule covers the remaining regular real source points. -/
theorem split_quartic_normalizes_real (E : HeadInterpretation ℝ)
    (G : Expr) (names : List String) (integerSuffix sectionId : String) (env : String → ℝ) (t : ℝ)
    (hc : env "c" ≠ 0) (hΔ : 0 ≤ env "b" ^ 2 - 4 * env "a" * env "c")
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined
      (Written.realFor G names sectionId) (Function.update env "x" v)
      (Written.mul G (Written.pwr Written.quartic))) :
    let J := Written.integerFor integerSuffix G names sectionId
    let P := Written.positiveRealFor G names sectionId
    let N := Written.negativeRealFor G names sectionId
    let A := Written.realFor G names sectionId
    (∃ j : ℤ, env "p" = j) ∧ (CoverageReading.real E).AppliesAt J env t ∨
      0 < env "c" ∧ 0 ≤ env "b" + Real.sqrt (env "b" ^ 2 - 4 * env "a" * env "c") ∧
        (CoverageReading.real E).AppliesAt P env t ∨
      env "c" < 0 ∧ (CoverageReading.real E).AppliesAt N env t ∨
      0 < env "c" ∧ env "b" + Real.sqrt (env "b" ^ 2 - 4 * env "a" * env "c") < 0 ∧
        (¬ ∃ j : ℤ, env "p" = j) ∧ (CoverageReading.real E).AppliesAt A env t := by
  intro J P N A
  let I := FieldInterpretation.real.withHeadInterpretation E
  let L := InterpretationLaws.realWithHeads E
  have sqdom : (∃ n, I.toInt? 2 = some n ∧ (n < 0 → ¬env "b" = 0)) ∨
      (PowerExtension.realWithHeads E).powDefined (env "b") 2 :=
    .inl ⟨2, (I.toInt?_eq _ _).2 (by norm_num), by omega⟩
  have disc := (lt_or_eq_of_le hΔ).imp_right Eq.symm
  by_cases hj : ∃ j : ℤ, env "p" = j
  · obtain ⟨j, hj⟩ := hj
    refine .inl ⟨⟨j, hj⟩, ?_, h⟩
    simp only [J, Written.integerFor, Written.written, Written.discr, Written.c, Written.a, Written.b,
      Written.sq, Written.mul, Written.add, Written.neg, CoverageReading.real, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers,
      conditionHoldsWithPowers_pred]
    read_rule
    rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, L.pow.pow_two]
    exact ⟨hc, ⟨sqdom, disc⟩, j, (I.toInt?_eq _ _).2 hj⟩
  rcases lt_or_gt_of_ne hc with hn | hp
  · refine .inr (.inr (.inl ⟨hn, ?_, h⟩))
    simp only [N, Written.negativeRealFor, Written.written, Written.discr, Written.c, Written.a,
      Written.b, Written.sq, Written.mul, Written.add, Written.neg, CoverageReading.real,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers,
      conditionHoldsWithPowers_pred]
    read_rule
    rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, L.pow.pow_two]
    exact ⟨hn, sqdom, disc⟩
  by_cases hh : 0 ≤ env "b" + Real.sqrt (env "b" ^ 2 - 4 * env "a" * env "c")
  · refine .inr (.inl ⟨hp, hh, ?_, h⟩)
    simp only [P, Written.positiveRealFor, Written.written, Written.discr, Written.c, Written.a,
      Written.b, Written.sq, Written.mul, Written.add, Written.neg, Written.root, CoverageReading.real,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers,
      conditionHoldsWithPowers_pred]
    read_rule
    rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, L.pow.pow_two]
    exact ⟨hp, ⟨sqdom, OSR.Toolkit.intValue_real_two, hΔ⟩, (lt_or_eq_of_le hh).imp_right Eq.symm⟩
  · refine .inr (.inr (.inr ⟨hp, lt_of_not_ge hh, hj, ?_, h⟩))
    simp only [A, Written.realFor, Written.written, Written.discr, Written.c, Written.a, Written.b,
      Written.sq, Written.mul, Written.add, Written.neg, CoverageReading.real, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers,
      conditionHoldsWithPowers_pred]
    read_rule
    rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, L.pow.pow_two]
    exact ⟨hc, sqdom, disc⟩

/-- The choices for a real quartic with two half orders and an even weight.
These choices select the first normalization, not the terminal for its residual. -/
def doubleHalfNormalizations : List CalculusRule :=
  [Written.realRule, WrittenCubic.ZeroIntercept.rule, WrittenCubic.ConstantBinomial.rule, WrittenCubic.rule]

/-- Every local source point of a real, genuine quartic at these fixed orders
has a normalized residual. A split quartic hands off to the binomial family;
an unsplit quartic is normalized according to the binomial coefficients. -/
theorem real_double_half_normalizes (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ)
    (hc : env "c" ≠ 0) {j k l : ℤ}
    (hj : env "m" / 2 = j) (hk : env "q" + 1 / 2 = k) (hl : env "p" + 1 / 2 = l)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined WrittenCubic.rule
      (Function.update env "x" v) (WrittenConic.integrand WrittenConic.x WrittenConic.q)) :
    ∃ r ∈ doubleHalfNormalizations, (CoverageReading.real E).AppliesAt r env t := by
  have hj' : env "m" * 2⁻¹ = (j : ℝ) := by simpa only [div_eq_mul_inv] using hj
  have hk' : env "q" + 2⁻¹ = (k : ℝ) := by simpa only [div_eq_mul_inv, one_mul] using hk
  have hl' : env "p" + 2⁻¹ = (l : ℝ) := by simpa only [div_eq_mul_inv, one_mul] using hl
  let I := FieldInterpretation.real.withHeadInterpretation E
  have im : (I.toInt? (env "m" * 2⁻¹)) = some j := (I.toInt?_eq _ _).2 hj'
  have iq : (I.toInt? (env "q" + 2⁻¹)) = some k := (I.toInt?_eq _ _).2 hk'
  have ip : (I.toInt? (env "p" + 2⁻¹)) = some l := (I.toInt?_eq _ _).2 hl'
  let L := InterpretationLaws.realWithHeads E
  have sqdom : (∃ n, I.toInt? 2 = some n ∧ (n < 0 → ¬env "b" = 0)) ∨
      (PowerExtension.realWithHeads E).powDefined (env "b") 2 :=
    .inl ⟨2, (I.toInt?_eq _ _).2 (by norm_num), by omega⟩
  have invdom : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨
      (PowerExtension.realWithHeads E).powDefined 2 (-1) :=
    .inl ⟨-1, (I.toInt?_eq _ _).2 (by norm_num), fun _ => trivial⟩
  by_cases hs : 0 ≤ env "b" ^ 2 - 4 * env "a" * env "c"
  · refine ⟨Written.realRule, by simp [doubleHalfNormalizations], ?_, h⟩
    simp only [Written.realRule, Written.realFor, Written.written, Written.discr, Written.c, Written.a, Written.b,
      Written.sq, Written.mul, Written.add, Written.neg, CoverageReading.real, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
    read_rule
    constructor
    · exact hc
    · rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, L.pow.pow_two]
      exact ⟨sqdom, (lt_or_eq_of_le hs).imp_right Eq.symm⟩
  · have hΔ : 0 < 4 * env "a" * env "c" - env "b" ^ 2 := by linarith
    by_cases hd : env "d" = 0
    · refine ⟨WrittenCubic.ZeroIntercept.rule, by simp [doubleHalfNormalizations], ?_, h⟩
      simp only [WrittenCubic.ZeroIntercept.rule, WrittenCubic.ZeroIntercept.ruleFor, WrittenCubic.halfWeight, WrittenCubic.shift, WrittenConic.d,
        WrittenConic.m, WrittenConic.q, WrittenConic.div, WrittenConic.mul, WrittenConic.add,
        CoverageReading.real, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
      read_rule
      simp only [L.pow.pow_neg_one, one_mul]
      exact ⟨hd, ⟨invdom, ⟨j, im⟩⟩, invdom, ⟨k, iq⟩⟩
    by_cases he : env "e" = 0
    · refine ⟨WrittenCubic.ConstantBinomial.rule, by simp [doubleHalfNormalizations], ?_, h⟩
      simp only [WrittenCubic.ConstantBinomial.rule, WrittenCubic.ConstantBinomial.ruleFor, WrittenCubic.discriminantFor,
        List.cons_append, List.nil_append, Bool.false_eq_true, ite_false, WrittenCubic.halfWeight, WrittenCubic.shift,
        WrittenCubic.discriminant, WrittenCubic.a, WrittenCubic.b, WrittenCubic.c, WrittenConic.sq, WrittenConic.sub,
        WrittenConic.e, WrittenConic.m, WrittenConic.p, WrittenConic.div, WrittenConic.mul, WrittenConic.add,
        CoverageReading.real, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
      read_rule
      rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, L.pow.pow_two]
      simp only [L.pow.pow_neg_one, one_mul]
      exact ⟨he, ⟨sqdom, hΔ⟩, ⟨invdom, ⟨j, im⟩⟩, invdom, ⟨l, ip⟩⟩
    · refine ⟨WrittenCubic.rule, by simp [doubleHalfNormalizations], ?_, h⟩
      simp only [WrittenCubic.rule, WrittenCubic.ruleFor, WrittenCubic.conditions, WrittenCubic.conditionsFor,
        WrittenCubic.discriminantFor, Bool.false_eq_true, ite_false, WrittenCubic.halfWeight, WrittenCubic.shift,
        WrittenCubic.discriminant, WrittenCubic.a, WrittenCubic.b, WrittenCubic.c, WrittenConic.sq, WrittenConic.sub,
        WrittenConic.d, WrittenConic.e, WrittenConic.m, WrittenConic.q, WrittenConic.p,
        WrittenConic.div, WrittenConic.mul, WrittenConic.add,
        CoverageReading.real, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
      read_rule
      rw [realWithHeads_lt, neg_one_mul, ← sub_eq_add_neg, L.pow.pow_two]
      simp only [L.pow.pow_neg_one, one_mul]
      exact ⟨⟨sqdom, hΔ⟩, hd, he, ⟨invdom, ⟨j, im⟩⟩, ⟨invdom, ⟨k, iq⟩⟩, invdom, ⟨l, ip⟩⟩

/-- The literal unsplit, nondegenerate double radical reaches the reciprocal
chart without requiring the matcher to supply a missing quadratic term. -/
theorem real_literal_double_half_reciprocal_normalizes (E : HeadInterpretation ℝ)
    (env : String → ℝ) (t : ℝ) (hΔ : 0 < env "a" * env "c")
    (hd : env "d" ≠ 0) (he : env "e" ≠ 0) {j k l : ℤ}
    (hj : env "m" / 2 = j) (hk : env "q" + 1 / 2 = k) (hl : env "p" + 1 / 2 = l)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined WrittenCubic.literalRule
      (Function.update env "x" v) (WrittenConic.integrandFor true WrittenConic.x WrittenConic.q)) :
    (CoverageReading.real E).AppliesAt WrittenCubic.literalRule env t := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let L := InterpretationLaws.realWithHeads E
  have invdom : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨
      (PowerExtension.realWithHeads E).powDefined 2 (-1) :=
    .inl ⟨-1, (I.toInt?_eq _ _).2 (by norm_num), fun _ => trivial⟩
  refine ⟨?_, h⟩
  simp only [WrittenCubic.literalRule, WrittenCubic.ruleFor, WrittenCubic.conditionsFor,
    WrittenCubic.discriminantFor, ite_true, WrittenCubic.halfWeight, WrittenCubic.shift,
    WrittenCubic.a, WrittenCubic.c, WrittenConic.d, WrittenConic.e, WrittenConic.m, WrittenConic.q,
    WrittenConic.p, WrittenConic.div, WrittenConic.mul, WrittenConic.add, CoverageReading.real,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers,
    conditionHoldsWithPowers_pred]
  read_rule
  rw [realWithHeads_lt]
  simp only [L.pow.pow_neg_one, one_mul]
  refine ⟨by simpa only [mul_assoc] using mul_pos (by norm_num : (0 : ℝ) < 4) hΔ,
    hd, he, ⟨invdom, j, (I.toInt?_eq _ _).2 ?_⟩,
    ⟨invdom, k, (I.toInt?_eq _ _).2 ?_⟩, invdom, l, (I.toInt?_eq _ _).2 ?_⟩
  · simpa only [div_eq_mul_inv] using hj
  · simpa only [one_div] using hk
  · simpa only [one_div] using hl

/-- First normalization at all defined real source points of the weighted
literal biquadratic with two half orders and nonzero quartic coefficient.
When the binomial is constant, the selected rule applies after extracting it. -/
def literalDoubleHalfNormalizations : List CalculusRule :=
  [Written.positiveEvenRule, Written.negativeEvenRule, WrittenCubic.ZeroIntercept.literalRule,
    WrittenCubic.ConstantBinomial.literalRule, WrittenCubic.literalRule]

theorem real_literal_double_half_normalizes (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ)
    (hc : env "c" ≠ 0) {j k l : ℤ}
    (hj : env "m" / 2 = j) (hk : env "q" + 1 / 2 = k) (hl : env "p" + 1 / 2 = l)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined WrittenCubic.literalRule
      (Function.update env "x" v) (WrittenConic.integrandFor true WrittenConic.x WrittenConic.q)) :
    ∃ r ∈ literalDoubleHalfNormalizations, (CoverageReading.real E).AppliesAt r env t := by
  by_cases hΔ : 0 < env "a" * env "c"
  · let I := FieldInterpretation.real.withHeadInterpretation E
    let L := InterpretationLaws.realWithHeads E
    have im := (I.toInt?_eq _ j).2 (show env "m" * 2⁻¹ = j by simpa only [div_eq_mul_inv] using hj)
    have iq := (I.toInt?_eq _ k).2 (show env "q" + 2⁻¹ = k by simpa only [one_div] using hk)
    have ip := (I.toInt?_eq _ l).2 (show env "p" + 2⁻¹ = l by simpa only [one_div] using hl)
    have invdom : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨
        (PowerExtension.realWithHeads E).powDefined 2 (-1) :=
      .inl ⟨-1, (I.toInt?_eq _ _).2 (by norm_num), fun _ => trivial⟩
    by_cases hd : env "d" = 0
    · refine ⟨WrittenCubic.ZeroIntercept.literalRule, by simp [literalDoubleHalfNormalizations], ?_, h⟩
      simp only [WrittenCubic.ZeroIntercept.literalRule, WrittenCubic.ZeroIntercept.ruleFor,
        WrittenCubic.halfWeight, WrittenCubic.shift, WrittenConic.d, WrittenConic.m, WrittenConic.q,
        WrittenConic.div, WrittenConic.add, WrittenConic.mul, CoverageReading.real, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
      read_rule
      simp only [L.pow.pow_neg_one, one_mul]
      exact ⟨hd, ⟨invdom, j, im⟩, invdom, k, iq⟩
    by_cases he : env "e" = 0
    · refine ⟨WrittenCubic.ConstantBinomial.literalRule, by simp [literalDoubleHalfNormalizations], ?_, ?_⟩
      · simp only [WrittenCubic.ConstantBinomial.literalRule, WrittenCubic.ConstantBinomial.ruleFor,
          WrittenCubic.discriminantFor, ite_true, List.nil_append, WrittenCubic.a, WrittenCubic.c, WrittenCubic.halfWeight,
          WrittenCubic.shift, WrittenConic.e, WrittenConic.m, WrittenConic.p,
          WrittenConic.div, WrittenConic.add, WrittenConic.mul, CoverageReading.real, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
        read_rule
        rw [realWithHeads_lt]
        simp only [L.pow.pow_neg_one, one_mul]
        exact ⟨by simpa only [mul_assoc] using mul_pos (by norm_num : (0 : ℝ) < 4) hΔ,
          ⟨invdom, j, im⟩, invdom, l, ip⟩
      · filter_upwards [h] with v hv
        exact ⟨hv.1.1, hv.2⟩
    · exact ⟨WrittenCubic.literalRule, by simp [literalDoubleHalfNormalizations],
        real_literal_double_half_reciprocal_normalizes E env t hΔ hd he hj hk hl h⟩
  · have hs : 0 ≤ -(4 * env "a" * env "c") := by
      rw [neg_nonneg, mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hΔ)
    obtain ⟨b, hb, -⟩ := split_biquadratic_normalizes_real E Written.weight
      ["a", "c", "d", "e", "f", "m", "p", "q"] "01_02_02_04" env t hc hs h
    cases b
    · exact ⟨Written.negativeEvenRule, by simp [literalDoubleHalfNormalizations], hb⟩
    · exact ⟨Written.positiveEvenRule, by simp [literalDoubleHalfNormalizations], hb⟩

/-- For a nondegenerate real binomial with just one radical, a real finite
or infinity chart applies at each point of the original source domain. -/
theorem real_single_conic_normalizes_for (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ)
    (hd : env "d" ≠ 0) (he : env "e" ≠ 0) {i j k : ℤ}
    (hi : env "m" = i) (hj : env "p" = j) (hk : env "q" + 1 / 2 = k)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined (WrittenConic.finiteRealRuleFor literal)
      (Function.update env "x" v) (WrittenConic.integrandFor literal WrittenConic.x WrittenConic.q)) :
    ∃ r ∈ [(WrittenConic.finiteRealRuleFor literal), (WrittenConic.infinityRealRuleFor literal)], (CoverageReading.real E).AppliesAt r env t := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  have hk' : env "q" + (2 : ℝ)⁻¹ = k := by simpa only [div_eq_mul_inv, one_mul] using hk
  have hTerm := (L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update env "x" t)
    (WrittenConic.integrandFor literal WrittenConic.x WrittenConic.q)).2.1 h.self_of_nhds
  have hRad : P.powDefined (env "d" + env "e" * t ^ 2) (env "q") := by
    cases literal <;> simp only [WrittenConic.integrandFor, WrittenConic.literalQuartic, WrittenConic.integrand,
      WrittenConic.binomial, WrittenConic.quartic, WrittenConic.x, WrittenConic.m, WrittenConic.d, WrittenConic.e,
      WrittenConic.q, WrittenConic.p, WrittenConic.sq, WrittenConic.mul, WrittenConic.add,
      Bool.false_eq_true, ite_false, ite_true] at hTerm <;> read_rule at hTerm <;> exact hTerm.1.2
  have hRoot := L.root_of_half _ _ k hRad hk'
  have hPos : 0 < env "d" + env "e" * t ^ 2 :=
    lt_of_le_of_ne hRoot.2 (L.pow.ne_zero _ _ hRad).symm
  have hCommon : ∀ c ∈ WrittenConic.conditions, (CoverageReading.real E).condition env c := by
    simp only [WrittenConic.conditions, WrittenConic.shifted, WrittenConic.m, WrittenConic.p, WrittenConic.q,
      WrittenConic.div, WrittenConic.add, WrittenConic.mul, CoverageReading.real, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
    read_rule
    simp only [L.pow.pow_neg_one, one_mul]
    refine ⟨⟨i, (I.toInt?_eq _ _).2 hi⟩, ⟨j, (I.toInt?_eq _ _).2 hj⟩, ?_, ⟨k, (I.toInt?_eq _ _).2 hk'⟩⟩
    exact .inl ⟨-1, (I.toInt?_eq _ _).2 (by norm_num), fun _ => trivial⟩
  rcases WrittenConic.real_chart_cover hd he hPos with h₁ | h₂
  · refine ⟨(WrittenConic.finiteRealRuleFor literal), by simp, ?_, h⟩
    intro c hc
    change c ∈ WrittenConic.conditions ++ _ at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hCommon c hc
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, WrittenConic.d,
          DefinedWithPowers, evalWithPowers, realWithHeads_lt] using h₁.1
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, WrittenConic.e,
          DefinedWithPowers, evalWithPowers] using he
  · refine ⟨(WrittenConic.infinityRealRuleFor literal), by simp, ?_, h⟩
    intro c hc
    change c ∈ WrittenConic.conditions ++ _ at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hCommon c hc
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, WrittenConic.d,
          DefinedWithPowers, evalWithPowers] using hd
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, WrittenConic.e,
          DefinedWithPowers, evalWithPowers, realWithHeads_lt] using h₂.2

/-- The complex infinity chart does not narrow the principal source domain.
Its square root of the nonzero constant coefficient needs no sign test. -/
theorem complex_single_conic_normalizes_for (literal : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (hd : env "d" ≠ 0) (he : env "e" ≠ 0) {i j k : ℤ}
    (hi : env "m" = i) (hj : env "p" = j) (hk : env "q" + 1 / 2 = k)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.complex E).defined (WrittenConic.infinityComplexRuleFor literal)
      (Function.update env "x" v) (WrittenConic.integrandFor literal WrittenConic.x WrittenConic.q)) :
    (CoverageReading.complex E).AppliesAt (WrittenConic.infinityComplexRuleFor literal) env t := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, h⟩
  simp only [WrittenConic.infinityComplexRuleFor, WrittenConic.ruleFor, WrittenConic.conditions,
    WrittenConic.shifted, WrittenConic.m, WrittenConic.p, WrittenConic.q, WrittenConic.d,
    WrittenConic.e, WrittenConic.div, WrittenConic.mul, WrittenConic.add, CoverageReading.complex,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, L.pow.pow_neg_one,
    one_mul, true_and]
  refine ⟨⟨i, (I.toInt?_eq _ _).2 hi⟩, ⟨j, (I.toInt?_eq _ _).2 hj⟩, ?_,
    by simpa using hd, by simpa using he⟩
  refine ⟨?_, k, (I.toInt?_eq _ _).2 ?_⟩
  · simp [Expr.closed, PrincipalDomain.complex, Expr.variesWith, Expr.varList]
  · have hh : (PowerExtension.complexWithHeads E).pow (2 : ℂ) (-1 : ℂ) = (2 : ℂ)⁻¹ := L.pow.pow_neg_one _
    push_cast
    simpa [hh, div_eq_mul_inv] using hk

/-- In the unweighted slice with just one radical, a real finite
or infinity chart applies at each point of the original source domain. -/
theorem real_unweighted_single_conic_normalizes_for (literal : Bool) (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ)
    (hd : env "d" ≠ 0) (he : env "e" ≠ 0) {j k : ℤ}
    (hj : env "p" = j) (hk : env "q" + 1 / 2 = k)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined (WrittenConic.unweightedFiniteRealRuleFor literal)
      (Function.update env "x" v) (WrittenConic.unweightedIntegrandFor literal WrittenConic.x WrittenConic.q)) :
    ∃ r ∈ [WrittenConic.unweightedFiniteRealRuleFor literal, WrittenConic.unweightedInfinityRealRuleFor literal], (CoverageReading.real E).AppliesAt r env t := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  have hk' : env "q" + (2 : ℝ)⁻¹ = k := by simpa only [div_eq_mul_inv, one_mul] using hk
  have hTerm := (L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update env "x" t)
    (WrittenConic.unweightedIntegrandFor literal WrittenConic.x WrittenConic.q)).2.1 h.self_of_nhds
  have hRad : P.powDefined (env "d" + env "e" * t ^ 2) (env "q") := by
    cases literal <;>
      simp only [WrittenConic.unweightedIntegrandFor, WrittenConic.literalQuartic,
        WrittenConic.unweightedIntegrand, WrittenConic.binomial, WrittenConic.quartic, WrittenConic.x,
        WrittenConic.d, WrittenConic.e, WrittenConic.q, WrittenConic.p, WrittenConic.sq,
        WrittenConic.mul, WrittenConic.add, Bool.false_eq_true, ite_false, ite_true] at hTerm <;>
      read_rule at hTerm <;> exact hTerm.1
  have hRoot := L.root_of_half _ _ k hRad hk'
  have hPos : 0 < env "d" + env "e" * t ^ 2 :=
    lt_of_le_of_ne hRoot.2 (L.pow.ne_zero _ _ hRad).symm
  have hCommon : ∀ c ∈ WrittenConic.unweightedConditions, (CoverageReading.real E).condition env c := by
    simp only [WrittenConic.unweightedConditions, WrittenConic.shifted, WrittenConic.m, WrittenConic.p, WrittenConic.q,
      WrittenConic.div, WrittenConic.add, WrittenConic.mul, CoverageReading.real, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
    read_rule
    simp only [L.pow.pow_neg_one, one_mul]
    refine ⟨⟨j, (I.toInt?_eq _ _).2 hj⟩, ?_, ⟨k, (I.toInt?_eq _ _).2 hk'⟩⟩
    exact .inl ⟨-1, (I.toInt?_eq _ _).2 (by norm_num), fun _ => trivial⟩
  rcases WrittenConic.real_chart_cover hd he hPos with h₁ | h₂
  · refine ⟨WrittenConic.unweightedFiniteRealRuleFor literal, by simp, ?_, h⟩
    intro c hc
    change c ∈ WrittenConic.unweightedConditions ++ _ at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hCommon c hc
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, WrittenConic.d,
          DefinedWithPowers, evalWithPowers, realWithHeads_lt] using h₁.1
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, WrittenConic.e,
          DefinedWithPowers, evalWithPowers] using he
  · refine ⟨WrittenConic.unweightedInfinityRealRuleFor literal, by simp, ?_, h⟩
    intro c hc
    change c ∈ WrittenConic.unweightedConditions ++ _ at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hCommon c hc
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, WrittenConic.d,
          DefinedWithPowers, evalWithPowers] using hd
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred, WrittenConic.e,
          DefinedWithPowers, evalWithPowers, realWithHeads_lt] using h₂.2

/-- The unweighted complex infinity chart preserves the principal source domain.
Its square root of the nonzero constant coefficient needs no sign test. -/
theorem complex_unweighted_single_conic_normalizes_for (literal : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (hd : env "d" ≠ 0) (he : env "e" ≠ 0) {j k : ℤ}
    (hj : env "p" = j) (hk : env "q" + 1 / 2 = k)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.complex E).defined (WrittenConic.unweightedInfinityComplexRuleFor literal)
      (Function.update env "x" v) (WrittenConic.unweightedIntegrandFor literal WrittenConic.x WrittenConic.q)) :
    (CoverageReading.complex E).AppliesAt (WrittenConic.unweightedInfinityComplexRuleFor literal) env t := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, h⟩
  simp only [WrittenConic.unweightedInfinityComplexRuleFor, WrittenConic.unweightedRuleFor,
    WrittenConic.unweightedConditions,
    WrittenConic.shifted, WrittenConic.m, WrittenConic.p, WrittenConic.q, WrittenConic.d,
    WrittenConic.e, WrittenConic.div, WrittenConic.mul, WrittenConic.add, CoverageReading.complex,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, L.pow.pow_neg_one,
    one_mul, true_and]
  refine ⟨⟨j, (I.toInt?_eq _ _).2 hj⟩, ?_,
    by simpa using hd, by simpa using he⟩
  refine ⟨?_, k, (I.toInt?_eq _ _).2 ?_⟩
  · simp [Expr.closed, PrincipalDomain.complex, Expr.variesWith, Expr.varList]
  · have hh : (PowerExtension.complexWithHeads E).pow (2 : ℂ) (-1 : ℂ) = (2 : ℂ)⁻¹ := L.pow.pow_neg_one _
    push_cast
    simpa [hh, div_eq_mul_inv] using hk

/-- The signed simple-pole row applies at every regular real source point
on its unsplit locus, including the origin. -/
theorem real_unweighted_simple_pole_normalizes (literal : Bool) (E : HeadInterpretation ℝ)
    (env : String → ℝ) (t : ℝ)
    (hΔ : WrittenCubic.SignedUnweighted.middle literal env ^ 2 < 4 * env "a" * env "c")
    (hd : env "d" ≠ 0) (he : env "e" ≠ 0) (hq : env "q" = 1 / 2) (hp : env "p" = -1 / 2)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined (WrittenCubic.SignedUnweighted.ruleFor literal)
      (Function.update env "x" v) (WrittenConic.unweightedIntegrandFor literal WrittenConic.x WrittenConic.q)) :
    (CoverageReading.real E).AppliesAt (WrittenCubic.SignedUnweighted.ruleFor literal) env t := by
  refine ⟨?_, h⟩
  have hc := (WrittenCubic.SignedUnweighted.conditions_iff literal E env).2 ⟨hΔ, hd, he, hq, hp⟩
  have each (cs : List Condition) (hall : AllConditionsHold (WrittenCubic.realField E)
      (WrittenCubic.realPowers E) env cs) : ∀ c ∈ cs, (CoverageReading.real E).condition env c := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ((InterpretationLaws.realWithHeads E).conditionHoldsWithPowers_iff_conditionHolds env k).2 hall.1
      · exact ih hall.2 k hk
  exact each _ hc

/-- For zero intercept the real square substitution needs no coefficient
sign guard: the nonzero local source radical already forces `e > 0`. -/
theorem real_unweighted_zero_intercept_normalizes_for (literal : Bool) (E : HeadInterpretation ℝ)
    (env : String → ℝ) (t : ℝ) {k : ℤ} (hd : env "d" = 0) (hk : env "q" + 1 / 2 = k)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined (WrittenCubic.UnweightedZeroIntercept.ruleFor literal)
      (Function.update env "x" v) (WrittenConic.unweightedIntegrandFor literal WrittenConic.x WrittenConic.q)) :
    (CoverageReading.real E).AppliesAt (WrittenCubic.UnweightedZeroIntercept.ruleFor literal) env t := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let L := InterpretationLaws.realWithHeads E
  have hk' : env "q" + (2 : ℝ)⁻¹ = k := by simpa only [div_eq_mul_inv, one_mul] using hk
  refine ⟨?_, h⟩
  simp only [WrittenCubic.UnweightedZeroIntercept.ruleFor, WrittenCubic.shift, WrittenConic.d, WrittenConic.q,
    WrittenConic.div, WrittenConic.add, WrittenConic.mul, CoverageReading.real, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
  read_rule
  simp only [L.pow.pow_neg_one, one_mul]
  exact ⟨hd, .inl ⟨-1, (I.toInt?_eq _ _).2 (by norm_num), fun _ => trivial⟩, ⟨k, (I.toInt?_eq _ _).2 hk'⟩⟩

/-- For zero intercept the complex square substitution applies throughout
the principal source domain, without testing a separate constant root. -/
theorem complex_unweighted_zero_intercept_normalizes_for (literal : Bool) (E : HeadInterpretation ℂ)
    (env : String → ℂ) (t : ℂ) {k : ℤ} (hd : env "d" = 0) (hk : env "q" + 1 / 2 = k)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.complex E).defined (WrittenConic.UnweightedZeroInterceptComplex.ruleFor literal)
      (Function.update env "x" v) (WrittenConic.unweightedIntegrandFor literal WrittenConic.x WrittenConic.q)) :
    (CoverageReading.complex E).AppliesAt (WrittenConic.UnweightedZeroInterceptComplex.ruleFor literal) env t := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, h⟩
  simp only [WrittenConic.UnweightedZeroInterceptComplex.ruleFor, WrittenConic.shifted, WrittenConic.q,
    WrittenConic.d, WrittenConic.div, WrittenConic.mul, WrittenConic.add, CoverageReading.complex,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, evalWithPowers, L.pow.pow_neg_one, one_mul, true_and]
  refine ⟨by simpa using hd, ?_, k, (I.toInt?_eq _ _).2 ?_⟩
  · simp [Expr.closed, PrincipalDomain.complex, Expr.variesWith, Expr.varList]
  · have hh : (PowerExtension.complexWithHeads E).pow (2 : ℂ) (-1 : ℂ) = (2 : ℂ)⁻¹ := L.pow.pow_neg_one _
    push_cast
    simpa [hh, div_eq_mul_inv] using hk

/-- The weighted real square substitution needs no additional sign
condition at a defined source point. -/
theorem real_weighted_zero_intercept_normalizes (E : HeadInterpretation ℝ)
    (env : String → ℝ) (t : ℝ) {j k : ℤ} (hd : env "d" = 0)
    (hj : env "m" / 2 = j) (hk : env "q" + 1 / 2 = k)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.real E).defined WrittenCubic.ZeroIntercept.rule
      (Function.update env "x" v) (WrittenConic.integrand WrittenConic.x WrittenConic.q)) :
    (CoverageReading.real E).AppliesAt WrittenCubic.ZeroIntercept.rule env t := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let L := InterpretationLaws.realWithHeads E
  have hj' : env "m" * (2 : ℝ)⁻¹ = j := by simpa only [div_eq_mul_inv] using hj
  have hk' : env "q" + (2 : ℝ)⁻¹ = k := by simpa only [div_eq_mul_inv, one_mul] using hk
  refine ⟨?_, h⟩
  simp only [WrittenCubic.ZeroIntercept.rule, WrittenCubic.ZeroIntercept.ruleFor, WrittenCubic.halfWeight, WrittenCubic.shift,
    WrittenConic.d, WrittenConic.m, WrittenConic.q, WrittenConic.div, WrittenConic.add,
    WrittenConic.mul, CoverageReading.real, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
  read_rule
  simp only [L.pow.pow_neg_one, one_mul]
  have hInv : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨
      (PowerExtension.realWithHeads E).powDefined 2 (-1) :=
    .inl ⟨-1, (I.toInt?_eq _ _).2 (by norm_num), fun _ => trivial⟩
  exact ⟨hd, ⟨hInv, ⟨j, (I.toInt?_eq _ _).2 hj'⟩⟩, hInv, ⟨k, (I.toInt?_eq _ _).2 hk'⟩⟩

/-- The complex square substitution covers the weighted zero-intercept
case on the principal source domain without imposing an auxiliary cut. -/
theorem complex_weighted_zero_intercept_normalizes_for (literal : Bool) (E : HeadInterpretation ℂ)
    (env : String → ℂ) (t : ℂ) {j k : ℤ} (hd : env "d" = 0)
    (hj : env "m" / 2 = j) (hk : env "q" + 1 / 2 = k)
    (h : ∀ᶠ v in 𝓝 t, (CoverageReading.complex E).defined (WrittenConic.ZeroInterceptComplex.ruleFor literal)
      (Function.update env "x" v) (WrittenConic.integrandFor literal WrittenConic.x WrittenConic.q)) :
    (CoverageReading.complex E).AppliesAt (WrittenConic.ZeroInterceptComplex.ruleFor literal) env t := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, h⟩
  simp only [WrittenConic.ZeroInterceptComplex.ruleFor, WrittenConic.ZeroInterceptComplex.halfWeight,
    WrittenConic.shifted, WrittenConic.m, WrittenConic.q, WrittenConic.d, WrittenConic.div,
    WrittenConic.mul, WrittenConic.add, CoverageReading.complex, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    evalWithPowers, L.pow.pow_neg_one, one_mul, true_and]
  have hh : (PowerExtension.complexWithHeads E).pow (2 : ℂ) (-1 : ℂ) = (2 : ℂ)⁻¹ := L.pow.pow_neg_one _
  have hj' : I.toInt? (env "m" * (PowerExtension.complexWithHeads E).pow 2 (-1)) = some j := by
    apply (I.toInt?_eq _ _).2
    rw [hh, ← div_eq_mul_inv]
    exact hj
  have hk' : I.toInt? (env "q" + (PowerExtension.complexWithHeads E).pow 2 (-1)) = some k := by
    apply (I.toInt?_eq _ _).2
    rw [hh, ← one_div]
    exact hk
  refine ⟨by simpa using hd, ⟨?_, j, ?_⟩, ?_, k, ?_⟩
  · simp [Expr.closed, PrincipalDomain.complex, Expr.variesWith, Expr.varList]
  · simpa using hj'
  · simp [Expr.closed, PrincipalDomain.complex, Expr.variesWith, Expr.varList]
  · simpa using hk'

/-- The source of the unweighted nondegenerate single-conic problem has
no real sign selector. The two real alternatives supply that selector. -/
abbrev unweightedSingleConicSource : CalculusRule := WrittenConic.unweightedInfinityComplexRule

/-- The real chart alternatives cover every local source point of the
weighted nondegenerate single-conic problem. -/
theorem weighted_single_conic_covered_real (literal : Bool := false) :
    (WrittenConic.infinityComplexRuleFor literal).CoveredByVariants []
      [WrittenConic.finiteRealRuleFor literal, WrittenConic.infinityRealRuleFor literal] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · let E : HeadInterpretation ℝ := .none
    let env (s : String) : ℝ := if s = "p" ∨ s = "m" then 0 else if s = "q" then -(1 / 2) else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let L := InterpretationLaws.realWithHeads E
    refine ⟨E, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · simp only [WrittenConic.infinityComplexRuleFor, WrittenConic.ruleFor, WrittenConic.conditions,
        WrittenConic.shifted, WrittenConic.m, WrittenConic.p, WrittenConic.q, WrittenConic.d, WrittenConic.e,
        WrittenConic.div, WrittenConic.add, WrittenConic.mul, CoverageReading.real, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
      read_rule
      simp only [L.pow.pow_neg_one, one_mul, env, String.reduceEq, ite_true, ite_false]
      exact ⟨⟨0, (I.toInt?_eq _ _).2 (by norm_num)⟩, ⟨0, (I.toInt?_eq _ _).2 (by norm_num)⟩,
        ⟨.inl ⟨-1, (I.toInt?_eq _ _).2 (by norm_num), by norm_num⟩,
          ⟨0, (I.toInt?_eq _ _).2 (by norm_num)⟩⟩, one_ne_zero, one_ne_zero⟩
    · have hn : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := Ioi_mem_nhds (by norm_num)
      filter_upwards [hn] with v hv
      apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
      change TermIsDefined _ _ _ (WrittenConic.integrandFor literal WrittenConic.x WrittenConic.q)
      cases literal <;>
      simp only [WrittenConic.integrandFor, WrittenConic.literalQuartic, WrittenConic.integrand,
        WrittenConic.binomial, WrittenConic.quartic, WrittenConic.x, WrittenConic.d, WrittenConic.e,
        WrittenConic.m, WrittenConic.q, WrittenConic.p, WrittenConic.sq, WrittenConic.mul, WrittenConic.add,
        Bool.false_eq_true, ite_true, ite_false] <;> read_rule <;>
      simp only [WrittenConic.infinityComplexRuleFor, WrittenConic.ruleFor, WrittenConic.x, Function.update_apply,
        env, String.reduceEq, false_or, or_true, ite_true, ite_false, one_mul] <;>
      exact ⟨⟨.inl hv, .inl (by positivity)⟩, .inl (by positivity)⟩
  · intro E _ env t ht
    obtain ⟨hc, h⟩ := ht
    let I := FieldInterpretation.real.withHeadInterpretation E
    let L := InterpretationLaws.realWithHeads E
    simp only [WrittenConic.infinityComplexRuleFor, WrittenConic.ruleFor, WrittenConic.conditions,
      WrittenConic.shifted, WrittenConic.m, WrittenConic.p, WrittenConic.q, WrittenConic.d, WrittenConic.e,
      WrittenConic.div, WrittenConic.add, WrittenConic.mul, CoverageReading.real, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ConditionHoldsWithPowers, conditionHoldsWithPowers_pred] at hc
    read_rule at hc
    simp only [L.pow.pow_neg_one, one_mul] at hc
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨_, ⟨k, hk⟩⟩, hd, he⟩ := hc
    exact real_single_conic_normalizes_for literal E env t hd he ((I.toInt?_eq _ _).1 hi) ((I.toInt?_eq _ _).1 hj)
      (by simpa only [div_eq_mul_inv, one_mul] using (I.toInt?_eq _ _).1 hk) h

/-- The real chart alternatives cover every local source point of the
unweighted nondegenerate single-conic problem. -/
theorem unweighted_single_conic_covered_real (literal : Bool := false) :
    (WrittenConic.unweightedInfinityComplexRuleFor literal).CoveredByVariants []
      [WrittenConic.unweightedFiniteRealRuleFor literal, WrittenConic.unweightedInfinityRealRuleFor literal] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · let E : HeadInterpretation ℝ := .none
    let env (s : String) : ℝ := if s = "p" then 0 else if s = "q" then -(1 / 2) else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let L := InterpretationLaws.realWithHeads E
    refine ⟨E, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · simp only [WrittenConic.unweightedInfinityComplexRuleFor, WrittenConic.unweightedRuleFor, WrittenConic.unweightedConditions,
        WrittenConic.shifted, WrittenConic.p, WrittenConic.q, WrittenConic.d, WrittenConic.e,
        WrittenConic.div, WrittenConic.add, WrittenConic.mul, CoverageReading.real, List.cons_append,
        List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ConditionHoldsWithPowers, conditionHoldsWithPowers_pred]
      read_rule
      simp only [L.pow.pow_neg_one, one_mul, env, String.reduceEq, ite_true, ite_false]
      exact ⟨⟨0, (I.toInt?_eq _ _).2 (by norm_num)⟩,
        ⟨.inl ⟨-1, (I.toInt?_eq _ _).2 (by norm_num), by norm_num⟩,
          ⟨0, (I.toInt?_eq _ _).2 (by norm_num)⟩⟩, one_ne_zero, one_ne_zero⟩
    · apply Filter.Eventually.of_forall
      intro v
      apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
      change TermIsDefined _ _ _ (WrittenConic.unweightedIntegrandFor literal WrittenConic.x WrittenConic.q)
      cases literal <;>
      simp only [WrittenConic.unweightedIntegrandFor, WrittenConic.literalQuartic, WrittenConic.unweightedIntegrand,
        WrittenConic.binomial, WrittenConic.quartic, WrittenConic.x, WrittenConic.d, WrittenConic.e,
        WrittenConic.q, WrittenConic.p, WrittenConic.sq, WrittenConic.mul, WrittenConic.add,
        Bool.false_eq_true, ite_true, ite_false] <;> read_rule <;>
      simp only [WrittenConic.unweightedInfinityComplexRuleFor, WrittenConic.unweightedRuleFor, WrittenConic.x, Function.update_apply,
        env, String.reduceEq, ite_true, ite_false, one_mul] <;>
      exact ⟨.inl (by positivity), .inl (by positivity)⟩
  · intro E _ env t ht
    obtain ⟨hc, h⟩ := ht
    let I := FieldInterpretation.real.withHeadInterpretation E
    let L := InterpretationLaws.realWithHeads E
    simp only [WrittenConic.unweightedInfinityComplexRuleFor, WrittenConic.unweightedRuleFor, WrittenConic.unweightedConditions,
      WrittenConic.shifted, WrittenConic.p, WrittenConic.q, WrittenConic.d, WrittenConic.e,
      WrittenConic.div, WrittenConic.add, WrittenConic.mul, CoverageReading.real, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ConditionHoldsWithPowers, conditionHoldsWithPowers_pred] at hc
    read_rule at hc
    simp only [L.pow.pow_neg_one, one_mul] at hc
    obtain ⟨⟨j, hj⟩, ⟨_, ⟨k, hk⟩⟩, hd, he⟩ := hc
    exact real_unweighted_single_conic_normalizes_for literal E env t hd he ((I.toInt?_eq _ _).1 hj)
      (by simpa only [div_eq_mul_inv, one_mul] using (I.toInt?_eq _ _).1 hk) h

/-- The single principal-complex chart covers the same nondegenerate
unweighted source, without constraining the signs of the coefficients. -/
theorem unweighted_single_conic_covered_complex (literal : Bool := false) :
    (WrittenConic.unweightedInfinityComplexRuleFor literal).CoveredByVariants [] [WrittenConic.unweightedInfinityComplexRuleFor literal] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · let E : HeadInterpretation ℂ := .none
    let env (s : String) : ℂ := if s = "q" then -(1 / 2) else if s = "d" ∨ s = "e" ∨ s = "a" then 1 else 0
    let L := InterpretationLaws.complexWithHeads E
    have hh : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 2 ∈ Complex.slitPlane := by
      have h : ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 := by fun_prop
      exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hbody : ∀ᶠ v : ℂ in 𝓝 0, (CoverageReading.complex E).defined (WrittenConic.unweightedInfinityComplexRuleFor literal)
        (Function.update env "x" v) (WrittenConic.unweightedIntegrandFor literal WrittenConic.x WrittenConic.q) := by
      have h4 (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
      filter_upwards [hh] with v hv
      cases literal <;> simp (config := { decide := true }) [CoverageReading.complex,
        WrittenConic.unweightedInfinityComplexRuleFor, WrittenConic.unweightedRuleFor,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        WrittenConic.unweightedIntegrandFor, WrittenConic.literalQuartic, WrittenConic.unweightedIntegrand, WrittenConic.binomial, WrittenConic.quartic, WrittenConic.x,
        WrittenConic.d, WrittenConic.e, WrittenConic.q, WrittenConic.p, WrittenConic.sq, WrittenConic.mul,
        WrittenConic.add, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers,
        L.pow.pow_two, h4, env, Function.update_apply] <;>
      exact ⟨.inl hv, .inl Complex.one_mem_slitPlane⟩
    have hchart := complex_unweighted_single_conic_normalizes_for literal E env 0 (j := 0) (k := 0)
      (by simp [env]) (by simp [env]) (by simp [env]) (by norm_num [env]) hbody
    exact ⟨E, env, 0, by simp [HeadInterpretation.Admits], hchart⟩
  · intro E _ env t ht
    exact ⟨WrittenConic.unweightedInfinityComplexRuleFor literal, List.mem_singleton_self _, ht⟩

/-- The single principal-complex chart covers the same nondegenerate
weighted source, without constraining the signs of the coefficients. -/
theorem weighted_single_conic_covered_complex (literal : Bool := false) :
    (WrittenConic.infinityComplexRuleFor literal).CoveredByVariants [] [WrittenConic.infinityComplexRuleFor literal] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · let E : HeadInterpretation ℂ := .none
    let env (s : String) : ℂ := if s = "q" then -(1 / 2) else if s = "d" ∨ s = "e" ∨ s = "a" ∨ s = "f" then 1 else 0
    let L := InterpretationLaws.complexWithHeads E
    have hh : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ^ 2 ∈ Complex.slitPlane := by
      have h : ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 := by fun_prop
      have hc : (2 : ℂ) ∈ Complex.slitPlane := by
        exact_mod_cast Complex.ofReal_mem_slitPlane.2 (by norm_num : (0 : ℝ) < 2)
      exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [show (1 : ℂ) + 1 ^ 2 = 2 by norm_num]; exact hc :
        (1 : ℂ) + 1 ^ 2 ∈ Complex.slitPlane))
    have hx : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
    have hbody : ∀ᶠ v : ℂ in 𝓝 1, (CoverageReading.complex E).defined (WrittenConic.infinityComplexRuleFor literal)
        (Function.update env "x" v) (WrittenConic.integrandFor literal WrittenConic.x WrittenConic.q) := by
      have h4 (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
      filter_upwards [hh, hx] with v hv hvx
      cases literal <;> simp (config := { decide := true }) [CoverageReading.complex,
        WrittenConic.infinityComplexRuleFor, WrittenConic.ruleFor,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        WrittenConic.integrandFor, WrittenConic.literalQuartic, WrittenConic.integrand, WrittenConic.binomial, WrittenConic.quartic, WrittenConic.x,
        WrittenConic.d, WrittenConic.e, WrittenConic.m, WrittenConic.q, WrittenConic.p, WrittenConic.sq, WrittenConic.mul,
        WrittenConic.add, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers,
        L.pow.pow_two, h4, env, Function.update_apply] <;>
      exact ⟨⟨.inl hvx, .inl hv⟩, .inl Complex.one_mem_slitPlane⟩
    have hchart := complex_single_conic_normalizes_for literal E env 1 (i := 0) (j := 0) (k := 0)
      (by simp [env]) (by simp [env]) (by simp [env]) (by simp [env]) (by norm_num [env]) hbody
    exact ⟨E, env, 1, by simp [HeadInterpretation.Admits], hchart⟩
  · intro E _ env t ht
    exact ⟨WrittenConic.infinityComplexRuleFor literal, List.mem_singleton_self _, ht⟩

end OSR.RubiExtension.Trinomials
