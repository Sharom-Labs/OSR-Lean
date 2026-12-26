module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules002To003OfTrinomialPowerByRewriting
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules011To012ByRewriting
public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsSqrtQuarticSubstitutionComplex -- shake: keep (export reads the proof through this layout module)
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To114AndUnreleasedRules092To099AndVersion4_16Rules007To042
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules090To095WithPowersOfQuadraticBinomialByExpansion
public import OSR.Toolkit.RuleApplicability
public import OSRTest.Witnesses.SampleValues
import OSR.Rubi.Chapter01.Section01_02_01_01.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Checks of rules (trinomial products, section 1.2.2): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section

open OSR OSR.Calculus

variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) :
    Defined I env Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.result → env "c" ≠ 0 ∨ env "p" = 0 := c_ne_zero_or_p_eq_zero_of_result_defined I env

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_02_02_04Rule090XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_02_02_04Rule089XSquaredOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

/-- Definedness of the original displayed coefficients already implies the appended guard. -/
theorem _root_.OSR.Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_02_02_04Rule096XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion := Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at *
    all_goals (repeat' constructor) <;> positivity
  · norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate,Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate := Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand_at_sample

theorem _root_.OSR.Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (ok : Defined I env Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result) :
    env "e" ≠ 0 := by
  intro zero
  norm_num [Rubi.rubi01_02_02_04Rule095XFourthPowerOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion,Defined,eval,toInt_neg_one,toInt_two,zero] at ok

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion := Rubi.rubi01_02_02_03Rule062SqrtQuarticTrinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample  : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion := by
  let sample := fun s:String => (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']
  ·
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero'] at * ; sampleDomain
  · projectNum [Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four,Real.sqrt_eq_zero']

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion := Rubi.rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_applies_somewhere_real_with_nonzero_integrand_at_sample

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="b" ∨ s="n2" then 2 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting := Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand [CharZero K] (I : FieldInterpretation K) : RuleAppliesAtOneWithNonzeroIntegrand I Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="b" then 2 else if s="n" ∨ s="n2" then 0 else (1:K)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]
  ·
    filter_upwards with z
    projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some] at *
  · projectNum [Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some]

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate := Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_complex_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.complex Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate := Rubi.rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_in_every_field_with_nonzero_integrand _

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_result_defined_only_if (env : String → ℝ)
    (src : Defined FieldInterpretation.real env Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting.integrals[0].2) :
    env "d"≠0 ∧ env "e"≠0 := by
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by simp)
  project [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,FieldInterpretation.real,Defined,eval,im] at src
  grind

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

variable {K : Type} [NontriviallyNormedField K]

open Filter Topology

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_weightedReductionHoldsWithVaryingParameters : WeightedReductionHoldsWithVaryingParameters Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate := weightedReductionHoldsWithVaryingParameters_of_weightedRecurrenceStep Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_weightedRecurrenceStep_real

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_weightedReductionHoldsWithVaryingParameters : WeightedReductionHoldsWithVaryingParameters Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate := weightedReductionHoldsWithVaryingParameters_of_weightedRecurrenceStep Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_weightedRecurrenceStep_real

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting := by
  let sample := fun s:String => if s="n2" ∨ s="d" then 2 else if s="c" then -1 else if s="a" then 6 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingNondegenerate,Rubi.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

theorem _root_.OSR.Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate := by
  let sample := fun s:String => if s="n2" then 2 else if s="d" then 2 else if s="c" then -1 else if s="b" then 0 else if s="a" then 4 else (1:ℝ)
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]
  · projectNum [Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewritingNondegenerate,Rubi.rubi01_02_02_01Rule011FunctionTimesTwoBinomialPowersRewriting,Defined,eval,Condition.Holds,sample,FieldInterpretation.real,intValue_real_neg_one,intValue_real_zero,intValue_real_one,intValue_real_two,intValue_real_three,intValue_real_four]

end

end OSR.Toolkit
