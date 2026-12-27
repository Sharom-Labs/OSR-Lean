module

public import OSR.Rubi.Chapter05.Section05_03_02.ProofsRules005To009WithPowersOfXBySubstitution
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules005To025
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules026To050OfLinearPowerByReduction
public import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules051To052OfLinearPowerByReduction
public import OSR.Toolkit.RuleApplicability
public import OSRTest.Witnesses.SampleValues
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm
import OSR.Rubi.Chapter07.Section07_03_07.ProofsRules018To020WithPowersOfArccothOrArctanhOfQuotientOfXBySqrtQuadraticBinomial
import OSR.Toolkit.IntegerLiterals
import OSRTest.Witnesses.InverseTangentSamples

@[expose] public section
noncomputable section

/-! Checks of rules (inverse tangent): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def sampleWithNNegativeAndPTwo (s : String) : ℝ :=
  if s="n" then -1 else if s="p" then 2 else if s="a" ∨ s="c" then 1 else 0

theorem exp_arccot_inv_linear_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting := arccot_and_arccoth_exp_and_power_rules_apply _ (by simp)

theorem arccot_inv_binomial_power_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi05_03_07Rule012FunctionTimesPowerOfArccotOfOneOverBinomialRewriting := arccot_and_arccoth_exp_and_power_rules_apply _ (by simp)

theorem x_power_times_arccot_power_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting := by
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  have zero : intValue? (0:ℝ)=some 0 := by simpa using intValue_real_intCast 0
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  refine ⟨sampleWithNNegativeAndPTwo,?_,?_,?_⟩
  · norm_num [Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting,sampleWithNNegativeAndPTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,two,neg]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with z hz
    norm_num [Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting,sampleWithNNegativeAndPTwo,Defined,eval,FieldInterpretation.real,neg,zero,two,hz]
  · norm_num [Rubi.rubi05_03_02Rule016XPowerTimesPowerOfLinearInArccotOfXPowerRewriting,sampleWithNNegativeAndPTwo,eval,FieldInterpretation.real,neg,zero,two]

noncomputable def arccotangentWithValueAtZero (z : ℝ) : ℝ := if z = 0 then Real.pi/2 else Real.arctan z⁻¹

noncomputable def arctanOfQuotientOrNone (y c : ℝ) : Option ℝ :=
  if c=0 then none else some (Real.arctan (y/c))

/-- Classify the native real argument rewrite on all nonzero input denominators. -/
theorem arctan_quotient_eq_arccotangent_iff (c : ℝ) :
    (∀ y : ℝ, y≠0 → _root_.OSR.Toolkit.arctanOfQuotientOrNone y c = some (_root_.OSR.Toolkit.arccotangentWithValueAtZero (c/y))) ↔ c≠0 := by
  constructor
  · intro all hc
    subst c
    have := all 1 one_ne_zero
    simp [_root_.OSR.Toolkit.arctanOfQuotientOrNone] at this
  · intro hc y hy
    simp [_root_.OSR.Toolkit.arctanOfQuotientOrNone,_root_.OSR.Toolkit.arccotangentWithValueAtZero,hc,div_ne_zero hc hy,inv_div]

theorem arccotangent_zero_and_arctan_quotient_none :
    _root_.OSR.Toolkit.arccotangentWithValueAtZero (0/1) = Real.pi/2 ∧ _root_.OSR.Toolkit.arctanOfQuotientOrNone 1 0 = none := by simp [_root_.OSR.Toolkit.arccotangentWithValueAtZero,_root_.OSR.Toolkit.arctanOfQuotientOrNone]

theorem arccotangent_div_linear_eq_arctan (a b c y : ℝ) (hc : c ≠ 0) (hy : a+b*y ≠ 0) :
    _root_.OSR.Toolkit.arccotangentWithValueAtZero (c/(a+b*y)) = Real.arctan (a/c+b*y/c) := by
  simp [_root_.OSR.Toolkit.arccotangentWithValueAtZero,div_ne_zero hc hy, inv_div, add_div]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

def RuleAppliesWithAllParametersOne (r : CalculusRule) : Prop :=
  let ρ : String → ℝ := fun _ => 1
  (∀ g ∈ r.conditions, g.Holds FieldInterpretation.real ρ) ∧
  (∀ᶠ t in 𝓝 (0 : ℝ), Defined FieldInterpretation.real (Function.update ρ "x" t) r.body) ∧
  eval FieldInterpretation.real (Function.update ρ "x" 0) r.body ≠ 0

theorem _root_.OSR.Rubi.rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesWithAllParametersOne Rubi.rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate := by
  norm_num [RuleAppliesWithAllParametersOne, Rubi.rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue_real_one, Real.tanh_eq_sinh_div_cosh]
  exact (Real.cosh_pos 1).ne'

theorem _root_.OSR.Rubi.rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesWithAllParametersOne Rubi.rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate := by
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), 1+t ≠ 0 :=
    (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num : 1+(0:ℝ) ≠ 0)
  norm_num [RuleAppliesWithAllParametersOne, Rubi.rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.coth, intValue_real_one, Real.tanh_eq_sinh_div_cosh]
  exact ⟨hn, (Real.cosh_pos 1).ne'⟩

end

section
open OSR OSR.Calculus Filter Topology

theorem eventually_pos_and_two_sub_sq_pos_near_one : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ 0<2-w^2 := by
  have c : ContinuousAt (fun w:ℝ => 2-w^2) 1 := by fun_prop
  exact (eventually_gt_nhds zero_lt_one).and (c.tendsto.eventually (eventually_gt_nhds (by norm_num)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem arccot_quadratic_power_split_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) Rubi.rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) Rubi.rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.body ≠ 0 := by
  refine ⟨Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,1,?_,?_,?_⟩
  · norm_num [Rubi.rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [eventually_pos_and_abs_inv_two_mul_lt_one] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [Rubi.rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,nz,pos,hp,lo,hi]
  · norm_num [Rubi.rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff,Rubi.Section07_03_07.artanh_half_ne_zero,Real.log_ne_zero_of_pos_of_ne_one]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology

theorem arccot_log_split_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) Rubi.rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) Rubi.rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion.body ≠ 0 := by
  refine ⟨Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,1,?_,?_,?_⟩
  · norm_num [Rubi.rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [eventually_pos_and_abs_inv_two_mul_lt_one] with w hw
    obtain ⟨pos,nz,hp,lo,hi⟩ := hw
    norm_num [Rubi.rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,nz,pos,hp,lo,hi]
  · norm_num [Rubi.rubi05_03_04Rule145LogOfXPowerTimesLinearInArccotOfXPowerOverXExpansion,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff,Rubi.Section07_03_07.artanh_half_ne_zero,Real.log_ne_zero_of_pos_of_ne_one]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem arccot_radical_by_parts_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) Rubi.rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) Rubi.rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.body ≠ 0 := by
  refine ⟨(Rubi.Section07_03_07.sampleWithGivenABAndMTwo 2 (-1)),1,?_,?_,?_⟩
  · norm_num [Rubi.rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [eventually_pos_and_two_sub_sq_pos_near_one] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,pos.ne',r.le,nz,sub_eq_add_neg] at r nz ⊢
    all_goals grind
  · norm_num [Rubi.rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff,Rubi.Section07_03_07.artanh_half_ne_zero,Real.log_ne_zero_of_pos_of_ne_one]

theorem arccot_radical_power_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) Rubi.rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) Rubi.rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body ≠ 0 := by
  refine ⟨(Rubi.Section07_03_07.sampleWithGivenABAndMTwo 2 (-1)),1,?_,?_,?_⟩
  · norm_num [Rubi.rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [eventually_pos_and_two_sub_sq_pos_near_one] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [Rubi.rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,pos.ne',r.le,nz,sub_eq_add_neg] at r nz ⊢
    all_goals grind
  · norm_num [Rubi.rubi05_03_07Rule022PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Rubi.Section07_03_07.sampleWithACDTwoAndBNZero,Rubi.Section07_03_07.sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff,Rubi.Section07_03_07.artanh_half_ne_zero,Real.log_ne_zero_of_pos_of_ne_one]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem arccot_binomial_by_parts_applies_somewhere_real : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.rubi05_03_07Rule002ArccotOfBinomialReduction.conditions, g.Holds FieldInterpretation.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update ρ "x" w) Rubi.rubi05_03_07Rule002ArccotOfBinomialReduction.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi05_03_07Rule002ArccotOfBinomialReduction.body ≠ 0 := by
  refine ⟨Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo 2 1 2 1 1,1,?_,?_,?_⟩
  · norm_num [Rubi.rubi05_03_07Rule002ArccotOfBinomialReduction,Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
    have pos : 0<w := by linarith
    obtain ⟨h,lo,hi⟩ := inv_between_neg_one_and_one_of_one_lt (show 1 < 2+w by linarith)
    obtain ⟨h',lo',hi'⟩ := inv_between_neg_one_and_one_of_one_lt (show 1 < 2*w by linarith)
    simp only [mul_inv_rev] at lo' hi'
    norm_num [Rubi.rubi05_03_07Rule002ArccotOfBinomialReduction,Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo,Defined,eval,FieldInterpretation.real,h,lo,hi,h',lo',hi',pos.ne']
  · have half := Rubi.Section07_03_07.artanh_ne_zero_of_pos_of_lt_one (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.Section07_03_07.artanh_ne_zero_of_pos_of_lt_one (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.rubi05_03_07Rule002ArccotOfBinomialReduction,Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff] at *

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem arccot_root_ratio_applies_somewhere_real : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ Rubi.rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions, g.Holds FieldInterpretation.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update ρ "x" w) Rubi.rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) Rubi.rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body ≠ 0 := by
  refine ⟨Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo 2 (-1) 1 8 (-4),1,?_,?_,?_⟩
  · norm_num [Rubi.rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [eventually_pos_and_two_sub_sq_pos_near_one] with w h
    obtain ⟨pos,r⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    have q : 0 < 8+-4*w^2 := by linarith
    have dq := (Real.sqrt_pos.mpr q).ne'
    norm_num [Rubi.rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo,Defined,eval,FieldInterpretation.real,sub_eq_add_neg] at *
    grind [Rubi.Section07_03_07.artanh_ne_zero_of_pos_of_lt_one,Real.artanh_eq_zero_iff]
  · have half := Rubi.Section07_03_07.artanh_ne_zero_of_pos_of_lt_one (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := Rubi.Section07_03_07.artanh_ne_zero_of_pos_of_lt_one (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [Rubi.rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Rubi.Section07_03_07.sampleWithGivenAToEAndMTwo,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff] at *

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

theorem exp_arctan_times_binomial_power_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting := exp_arctan_and_arctanh_rules_apply _ (by simp)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_03_02Rule005PowerOfLinearInArctanOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

theorem _root_.OSR.Rubi.rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_03_02Rule006PowerOfLinearInArccotOfXPowerOverXSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local macro "domainCheck" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi05_03_04Rule025PowerOfLinearInArctanOverSqrtQuadraticBinomialSubstitutionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi05_03_04Rule025PowerOfLinearInArctanOverSqrtQuadraticBinomialSubstitutionNondegenerate (Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (1)) (1/2:ℝ) := by
  constructor
  · norm_num [Rubi.rubi05_03_04Rule025PowerOfLinearInArctanOverSqrtQuadraticBinomialSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
  · filter_upwards [Ioo_mem_nhds (a:=(0:ℝ)) (b:=1) (by norm_num : _ < (1/2:ℝ)) (by norm_num : (1/2:ℝ) < _)] with w hw
    rcases hw with ⟨h₁,h₂⟩
    norm_num [Rubi.rubi05_03_04Rule025PowerOfLinearInArctanOverSqrtQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment]
    all_goals domainCheck

end

end OSR.Toolkit
