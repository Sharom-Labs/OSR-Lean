module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRules031To032OfThreeQuadraticBinomialPowersByExpansion
public import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRule014XPowerTimesThreeQuadraticBinomialPowersExpansion
public import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRules012To013OfXPowerAndTwoQuadraticBinomialPowersAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRules019To020OfXPower
public import OSR.Toolkit.QuadraticBinomialRuleCopies
public import OSR.Toolkit.RuleApplicability
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules007To013OfTwoQuadraticBinomialPowers
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Checks of rules (binomial products, sections 1.1.2.2 to 1.1.2.6): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy := by
  let sample : String → K := fun s => if s="d" then 5 else 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,Defined,eval,Condition.Holds,sample,toInt_one_eq_some,toInt_two]
  · filter_upwards with z
    projectNum [Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,Defined,eval,sample,toInt_one_eq_some,toInt_two]
  · projectNum [Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy,eval,sample,toInt_one_eq_some,toInt_two]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy := Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy := Rubi.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormCopy_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_05Rule010QuadraticBinomialPowerTimesQuadraticBinomialOverQuadraticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion.result) :
    env "b" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_05Rule003QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuadraticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem x_power_times_quadratic_binomial_power_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using intValue_real_intCast 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  have m : intValue? (-3:ℝ)=some (-3) := by simpa using intValue_real_intCast (-3)
  refine ⟨Rubi.Section01_01_02_03.sampleWithGivenBDM 1 0 (-3),?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,Condition.Holds,Defined,eval,FieldInterpretation.real,neg]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [Rubi.rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,Defined,eval,FieldInterpretation.real,one,two,m,hv]
  · projectNum [Rubi.rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,eval,FieldInterpretation.real,one,two,m]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *

  · norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *

  · norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion := Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate := Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z^2) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z^2) 1 ≠ 0)
    have h1 : ContinuousAt (fun z:K => 2+z^2) 1 := by fun_prop
    have v1 := h1.eventually_ne (by norm_num : (fun z:K => 2+z^2) 1 ≠ 0)
    filter_upwards [v0,v1] with z v0 v1
    norm_num [Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
    all_goals tauto
  · norm_num [Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion := Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion := Rubi.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion := by
  let sample := fun s:String => if s="c" ∨ s="m" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion := Rubi.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_real_with_heads_integer_exponents : ¬ ReductionHolds FieldInterpretation.real "x"
    (Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals :=
  Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_complex_with_heads_integer_exponents : ¬ ReductionHolds FieldInterpretation.complex "x"
    (Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.body Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.result Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.integrals :=
  Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_not_holds_of_laws_integer_exponents _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_not_holds_real_with_condition_e_ne_zero : ¬ ReductionHolds FieldInterpretation.real "x"
    (Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.conditions ++ [.ne (.var "e") (.int 0)]) Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.body Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.result Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion.integrals :=
  Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion_not_holds_real_with_heads_integer_exponents_aux

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion := Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate := by
  let sample := fun s:String => if s="p" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate := Rubi.rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion := Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate := by
  let sample := fun s:String => if s="p" ∨ s="q" then -1 else if s="c" then 2 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate,Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate := Rubi.rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := by
  let sample := fun _:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion := Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := by
  let sample := fun s:String => if s="m" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate := Rubi.rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

end

end OSR.Toolkit
