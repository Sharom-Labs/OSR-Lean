module

public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules019To025WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRules007To008OfXPowerAndTwoQuadraticBinomialPowersAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsRules001To025AndVersion4_16Rule067OfLinearPowerAndQuadraticPower
public import OSR.Rubi.Chapter03.Section03_01_02.ProofsRules003To004OfXPowerAndLinearInLogOfXPowerInClosedForm
public import OSR.Rubi.Chapter03.Section03_02_02.ProofsRule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules005To026OfExpOfArctanhByRewriting
public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules030To047ByRewriting
public import OSR.Rubi.Chapter07.Section07_03_07.ProofsRule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm
public import OSR.Rubi.Chapter07.Section07_03_07.ProofsRules018To020WithPowersOfArccothOrArctanhOfQuotientOfXBySqrtQuadraticBinomial
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.MiscellaneousHyperbolic
public import OSR.Toolkit.QuadraticBinomialRuleCopies
public import OSRTest.Witnesses.Applies
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules007To013OfTwoQuadraticBinomialPowers
import OSR.Toolkit.IntegerLiterals
import OSRTest.Witnesses.InverseTangentSamples

@[expose] public section
noncomputable section

/-! Checks of rules (general): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem hyperbolic_expansion_applies_with_nonzero_integrand (I : FieldInterpretation K) (ok : I.lnDefined 1 ∧ I.ln 1=0)
    (fn : ∀ sh : Bool, I.fnDefined (if sh then .sinh else .cosh) 1) (sh : Bool)
    (nz : I.fn (if sh then .sinh else .cosh) 1 ≠ 0) :
    ∃ env, (∀ g∈(logarithmPowerTimesHyperbolicOfLogarithmRuleNondegenerate sh).conditions,g.Holds I env) ∧
       (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) (_root_.OSR.Toolkit.logarithmPowerTimesHyperbolicOfLogarithm sh)) ∧ eval I env (_root_.OSR.Toolkit.logarithmPowerTimesHyperbolicOfLogarithm sh) ≠ 0 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨sampleWithGivenBAndMNZero 1,?_,hyperbolic_expansion_integrand_defined_near_one I ok fn sh 1,?_⟩
  · simp [logarithmPowerTimesHyperbolicOfLogarithmRuleNondegenerate,Condition.Holds,sampleWithGivenBAndMNZero,Defined,eval,negativeIfElseSelf,one]
  · cases sh <;> simpa [sampleWithGivenBAndMNZero,eval,zero,one,ok.2] using nz

abbrev LogarithmicRuleAppliesAtOneWithNonzeroIntegrand (I : FieldInterpretation K) (s : Bool) := ∃ env, (∀ g∈(logarithmPowerTimesHyperbolicOfLogarithmRuleNondegenerate s).conditions,g.Holds I env) ∧
  (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) (_root_.OSR.Toolkit.logarithmPowerTimesHyperbolicOfLogarithm s)) ∧ eval I env (_root_.OSR.Toolkit.logarithmPowerTimesHyperbolicOfLogarithm s)≠0

theorem logarithm_power_times_hyperbolic_rule_applies_real (s : Bool) : LogarithmicRuleAppliesAtOneWithNonzeroIntegrand .real s := @hyperbolic_expansion_applies_with_nonzero_integrand ℝ _ .real (by norm_num [FieldInterpretation.real]) real_hyperbolic_defined_at_one s (by
  cases s
  · exact (Real.cosh_pos 1).ne'
  · exact (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne')

theorem logarithm_power_times_hyperbolic_rule_applies_complex (s : Bool) : LogarithmicRuleAppliesAtOneWithNonzeroIntegrand .complex s := @hyperbolic_expansion_applies_with_nonzero_integrand ℂ _ .complex (by simp [FieldInterpretation.complex]) complex_hyperbolic_defined_at_one s (by
  cases s
  · change Complex.cosh 1≠0
    simpa only [← Complex.ofReal_one,← Complex.ofReal_cosh, ne_eq, Complex.ofReal_eq_zero] using (Real.cosh_pos 1).ne'
  · change Complex.sinh 1 ≠ 0
    simpa only [← Complex.ofReal_one,← Complex.ofReal_sinh, ne_eq, Complex.ofReal_eq_zero] using
      (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne')

end

end OSR.Toolkit

namespace OSR.Toolkit

end OSR.Toolkit

namespace OSR.Toolkit

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem arccoth_radical_power_corrected_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) Rubi.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) Rubi.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.body ≠ 0 := by
  refine ⟨(Rubi.Section07_03_07.sampleWithGivenABAndMTwo (-3) 1),2,?_,?_,?_⟩
  · norm_num [Rubi.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,Rubi.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [Rubi.Section07_03_07.eventually_sqrt_quotient_between_near_two] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,Rubi.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,pos.ne',r.le,nz,sub_eq_add_neg] at lo hi r nz ⊢
    all_goals grind
  · norm_num [Rubi.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,Rubi.rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff,Rubi.Section07_03_07.artanh_half_ne_zero,Real.log_ne_zero_of_pos_of_ne_one]
    have h := Rubi.Section07_03_07.artanh_half_ne_zero
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem arccoth_log_root_corrected_applies_somewhere_real : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign.conditions, g.Holds FieldInterpretation.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update ρ "x" w) Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign.body ≠ 0 := by
  refine ⟨Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo (-3) 1 1 (-12) 4,2,?_,?_,?_⟩
  · norm_num [Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign,Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [Rubi.Section07_03_07.eventually_sqrt_quotient_between_near_two_duplicate] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign,Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo,Defined,eval,FieldInterpretation.real,sub_eq_add_neg] at *
    grind [Rubi.Section07_03_07.artanh_ne_zero_of_pos_of_lt_one,Real.artanh_eq_zero_iff]
  · have half := Rubi.Section07_03_07.artanh_ne_zero_of_pos_of_lt_one (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.Section07_03_07.artanh_ne_zero_of_pos_of_lt_one (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign,Rubi.rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff] at *
    all_goals grind

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

theorem exp_arctanh_times_binomial_power_nondegenerate_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate := exp_arctan_and_arctanh_rules_apply _ (by simp)

end

section
open OSR OSR.Calculus Filter Topology

theorem exp_arctanh_times_linear_power_rule_applies_at_zero (r : CalculusRule) (hr : r=Rubi.rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate) :
    ∃ env : String → ℝ, (∀ g ∈ r.conditions, g.Holds .real env) ∧
      (∀ᶠ x in 𝓝 (0:ℝ), Defined .real (Function.update env r.x x) r.body) ∧
      eval .real (Function.update env r.x 0) r.body ≠ 0 := by
  refine ⟨Rubi.Section07_03_06.sampleWithDMOneAndGivenN 2,?_,Filter.Eventually.of_forall fun x => ?_,?_⟩ <;>
    subst r <;>
    norm_num [Rubi.rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingNondegenerate,Rubi.rubi07_03_06Rule043LinearPowerTimesExpOfArctanhOfLinearRewritingCopy,
      Condition.Holds,Defined,eval,FieldInterpretation.real,Rubi.Section07_03_06.sampleWithDMOneAndGivenN,intValue_real_one,intValue_real_neg_one]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy_not_holds_without_condition_c_ne_zero (I : FieldInterpretation K) :
    ¬ AntiderivativeHoldsUnderConditions I "x" (Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy.conditions ++ [Rubi.Section01_02_01_02.conditionMPlusTwoPPlusOneNonzero]) Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy.body Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy.result :=
  Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy_not_holds_of_laws_integer_exponents I _ (by norm_num [Rubi.Section01_02_01_02.conditionMPlusTwoPPlusOneNonzero, Condition.Holds, Defined, eval, sampleForRepeatedQuadratic])

def sampleWithECMOneAndGivenP (p : K) (s : String) : K :=
  if s = "p" then p else if s = "e" ∨ s = "c" ∨ s = "m" then 1 else 0

theorem _root_.OSR.Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy_not_holds_without_condition_nonresonance (I : FieldInterpretation K) :
    ¬ AntiderivativeHoldsUnderConditions I "x" (Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy.conditions ++ [Rubi.Section01_02_01_02.conditionCIsNonzero]) Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy.body Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy.result := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined (sampleWithECMOneAndGivenP (-1:K)) (1 : K)
  · norm_num [Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy, Rubi.Section01_02_01_02.conditionCIsNonzero, Condition.Holds, Defined, eval, sampleWithECMOneAndGivenP, h0, h1, h2, hm]
  · have nz : ∀ᶠ v : K in 𝓝 1, v≠0 := isOpen_ne.mem_nhds one_ne_zero
    filter_upwards [nz] with v hv
    norm_num [Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy, Defined, eval, sampleWithECMOneAndGivenP, h0, h1, h2, hm,hv]
  · norm_num [Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy, Defined, eval, sampleWithECMOneAndGivenP, h0, h1, h2, hm]

theorem rubi01_02_01_02_rule002_nondegenerate_applies (I : FieldInterpretation K) :
    ∃ env, (∀ g∈Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions,g.Holds I env) ∧
      (∀ᶠ v in 𝓝 (1:K), Defined I (Function.update env "x" v) Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.body) ∧
      eval I (Function.update env "x" 1) Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate.body≠0 := by
  have h0 : I.toInt? (0 : K) = some 0 := by simpa using I.toInt?_cast 0
  have h1 : I.toInt? (1 : K) = some 1 := by simpa using I.toInt?_cast 1
  have h2 : I.toInt? (2 : K) = some 2 := by simpa using I.toInt?_cast 2
  have hm : I.toInt? (-1 : K) = some (-1) := by simpa using I.toInt?_cast (-1)
  refine ⟨sampleWithECMOneAndGivenP 0, ?_, ?_, ?_⟩
  · norm_num [Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate, Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy, Rubi.Section01_02_01_02.conditionCIsNonzero, Rubi.Section01_02_01_02.conditionMPlusTwoPPlusOneNonzero, Condition.Holds, Defined, eval, sampleWithECMOneAndGivenP, h0, h1, h2, hm]
  · filter_upwards with v
    norm_num [Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate, Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy, Defined, eval, sampleWithECMOneAndGivenP, h0, h1, h2, hm]
  · norm_num [Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormNondegenerate, Rubi.rubi01_02_01_02Rule002LinearPowerTimesQuadraticPowerClosedFormCopy, eval, sampleWithECMOneAndGivenP, h0, h1, h2]

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi01_01_02_06_rule007_nondegenerate_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ),
    (∀ c ∈ Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions, c.Holds .real env) ∧
    (∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body) ∧
    eval .real (Function.update env "x" t) Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body ≠ 0 := by
  refine ⟨Rubi.Section01_01_02_06.sampleWithGivenACG 1 2 1,1,?_,(Rubi.Section01_01_02_06.rule_before_correction_applies_with_nonzero_integrand 1 2 1 (by norm_num)).2⟩
  norm_num [Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Rubi.Section01_01_02_06.sampleWithGivenACG,Condition.Holds,Defined,eval,FieldInterpretation.real]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem quadratic_binomial_power_times_quadratic_binomial_rule_applies (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate := by
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨Rubi.Section01_01_02_03.sampleWithGivenBDM 1 0 0,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Rubi.Section01_01_02_03.sampleWithGivenBDM,Condition.Holds,Defined,eval]
  · filter_upwards with v
    projectNum [Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Rubi.Section01_01_02_03.sampleWithGivenBDM,Defined,eval,one,two]
  · projectNum [Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Rubi.Section01_01_02_03.sampleWithGivenBDM,eval,one,two]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

theorem quadratic_binomial_power_times_quadratic_binomial_rule_applies_real : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate := quadratic_binomial_power_times_quadratic_binomial_rule_applies .real

theorem quadratic_binomial_power_times_quadratic_binomial_rule_applies_complex : RuleAppliesAtOneWithNonzeroIntegrand .complex Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate := quadratic_binomial_power_times_quadratic_binomial_rule_applies .complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem two_quadratic_binomial_powers_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using intValue_real_intCast 1
  refine ⟨Rubi.Section01_01_02_03.sampleWithGivenBDM 0 0 0,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Rubi.Section01_01_02_03.sampleWithGivenBDM,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards with v
    projectNum [Rubi.rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Rubi.Section01_01_02_03.sampleWithGivenBDM,Defined,eval,FieldInterpretation.real,one,two]
  · projectNum [Rubi.rubi01_01_02_03Rule006TwoQuadraticBinomialPowersReductionCopy,Rubi.Section01_01_02_03.sampleWithGivenBDM,eval,FieldInterpretation.real,one,two]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_applies_somewhere_real : ∃ env : String → ℝ, RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate env (-1) := by
  let env : String → ℝ := fun k => if k="c" ∨ k="h" then 2 else if k="q" then -3 else if k="n" ∨ k="p" then 0 else 1
  have im3 : intValue? (-3:ℝ)=some (-3) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have iz : intValue? (0:ℝ)=some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℝ)=some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,env,im3,im,iz,io,i2]
  · have hb : ∀ᶠ v in 𝓝 ((-1):ℝ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+((-1):ℝ)≠0)
    filter_upwards [hb] with v hq
    rnorm [Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,env,im3,im,iz,io,i2,hq]

theorem _root_.OSR.Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_applies_somewhere_complex : ∃ env : String → ℂ, RuleAppliesAtInItsVariable FieldInterpretation.complex Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate env 0 := by
  let env : String → ℂ := fun k => if k="c" ∨ k="h" then 2 else if k="e" then -1 else if k="m" ∨ k="q" ∨ k="A" then 0 else 1
  have im3 : intValue? (-3:ℂ)=some (-3) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have iz : intValue? (0:ℂ)=some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have io : intValue? (1:ℂ)=some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ)=some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env,?_,?_⟩
  · rnorm [Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,env,im3,im,iz,io,i2]
  · have ha : ∀ᶠ v in 𝓝 (0:ℂ), 1+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 1+(0:ℂ)≠0)
    have hb : ∀ᶠ v in 𝓝 (0:ℂ), 2+v≠0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : 2+(0:ℂ)≠0)
    filter_upwards [ha,hb] with v hp hq
    rnorm [Rubi.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,Defined,eval,FieldInterpretation.complex,env,im3,im,iz,io,i2,hp,hq]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- Pending a maintainer decision on children of already-strengthened rules. -/
def _root_.OSR.Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm : CalculusRule := { Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate with
  id := Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.id ++ "ConstantLogTerm"
  conditions := Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate.conditions ++ [constantLogTerm] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm_holds_complex_integer_exponents : Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm.Holds .complex := by
  intro env guards t source
  have c := guards constantLogTerm (by simp [Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm])
  simp [constantLogTerm,Condition.Holds,Defined,eval,FieldInterpretation.complex] at c
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℂ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have gm := guards (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm,Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate])
  norm_num [Condition.Holds,eval,Defined,FieldInterpretation.complex] at gm
  rcases hm : intValue? (env "m") with _ | k
  · have hh := source.self_of_nhds
    simp [Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm,Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate,Defined,eval,FieldInterpretation.complex,hm] at hh
  rcases hn : intValue? (env "n") with _ | j
  · have hh := source.self_of_nhds
    simp [Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm,Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate,Defined,eval,FieldInterpretation.complex,hn] at hh
  have mk := (intValue?_eq_some_iff _ _).1 hm
  have nj := (intValue?_eq_some_iff _ _).1 hn
  have incr : intValue? (env "m"+1)=some (k+1) := (intValue?_eq_some_iff _ _).2 (by rw [mk]; push_cast; ring)
  have hmk : (k:ℂ)+1 ≠ 0 := by simpa [mk] using gm.2
  have hd := gm.1
  have ht := source.self_of_nhds
  norm_num [Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm,Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn] at ht
  have base : env "d"*t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (mul_ne_zero hd (by grind))
    · exact Or.inr (by omega)
  constructor
  · filter_upwards [source] with v hv
    norm_num [Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm,Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate,Defined,eval,FieldInterpretation.complex,im,i2,hm,hn,incr,gm.1,gm.2] at hv ⊢
    grind
  · rcases c with hb | hz
    · have h := hasDerivAt_power_primitive (env "d") t (env "a") k hd hmk base
      simpa [Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm,Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate,eval,FieldInterpretation.complex,im,i2,hm,hn,incr,hb,mk] using h
    · have j0 : j=0 := by exact_mod_cast (hz.symm.trans nj).symm
      subst j
      have h := hasDerivAt_power_primitive (env "d") t (env "a"+env "b"*Complex.log (env "c")) k hd hmk base
      simpa [Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerateConstantLogTerm,Rubi.rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedFormNondegenerate,eval,FieldInterpretation.complex,im,i2,hm,hn,incr,hz,mk] using h

end

end OSR.Toolkit
