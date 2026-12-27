module

public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules043To045OfXPowerAndQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules052To054OfXPowerAndQuadraticBinomialPowerAndLinear
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules071To072OfXPowerAndLinearPowerAndQuadraticBinomialPowerByRewriting
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules094To096OfLinearPowerByExpansion
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules105To106WithPowersOfXAndLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules107To112WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules028To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.RuleApplicability
public import OSRTest.Witnesses.SampleValues
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules007To013OfTwoQuadraticBinomialPowers
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Checks of rules (binomial products, sections 1.1.2.8 and 1.1.2.9): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem linear_times_quadratic_binomial_power_over_x_sq_rule_applies : RuleAppliesAtOneWithNonzeroIntegrand .real Rubi.rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction := by
  have two : intValue? (2:ℝ)=some 2 := by simpa using intValue_real_intCast 2
  have one : intValue? (1:ℝ)=some 1 := by simpa using intValue_real_intCast 1
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using intValue_real_intCast (-1)
  refine ⟨Rubi.Section01_01_02_03.sampleWithGivenBDM 1 1 0,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,Condition.Holds,Defined,eval,FieldInterpretation.real,two]
  · filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ)≠0)] with v hv
    projectNum [Rubi.rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,Defined,eval,FieldInterpretation.real,one,two,neg,hv]
  · projectNum [Rubi.rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,Rubi.Section01_01_02_03.sampleWithGivenBDM,eval,FieldInterpretation.real,one,two,neg]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *

  · norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion := Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion := Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate := by
  let sample := fun s:String => (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards [] with z 
    norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *

  · norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate := Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate := Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion := by
  let sample := fun s:String => if s="c" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    have h0 : ContinuousAt (fun z:K => 2+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 2+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
    all_goals tauto
  · norm_num [Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion := Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion := Rubi.rubi01_01_02_08Rule109XPowerTimesQuadraticBinomialPowerOverLinearExpansion_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion := Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *

  · norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate,Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate := Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion := Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate,Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate := Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_08Rule043XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_08Rule112XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion.result) :
    env "d" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion := by
  let sample := fun s:String => if s="n" then -1 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion := Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate := by
  let sample := fun s:String => if s="n" then -1 else if s="d" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate := Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting := by
  let sample := fun s:String => if s="m" ∨ s="n" ∨ s="p" then 0 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
  · projectNum [Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting := Rubi.rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals[0].2) :
    env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting.integrals[0].2) :
    env "c"≠0 ∧ env "d"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

theorem _root_.OSR.Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

variable {K : Type} [NontriviallyNormedField K]

open Filter Topology

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_weightedReductionHoldsWithVaryingParameters : WeightedReductionHoldsWithVaryingParameters Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate := weightedReductionHoldsWithVaryingParameters_of_weightedRecurrenceStep Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_weightedReductionHoldsWithVaryingParameters : WeightedReductionHoldsWithVaryingParameters Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate := weightedReductionHoldsWithVaryingParameters_of_weightedRecurrenceStep Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_weightedRecurrenceStep_real

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingNondegenerate,Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate := by
  let sample := fun s:String => if s="c" then 2 else if s="b" then -1 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]; positivity
  · projectNum [Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

end

end OSR.Toolkit
