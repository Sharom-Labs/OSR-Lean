module

public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.InverseHyperbolicSamples
public import OSR.Toolkit.SampleValues
import OSR.FractionalPower.Semantics
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues

@[expose] public section
noncomputable section

/-! # Section 7.2.4, about the statements of its rules: where rule 8 applies, and sample points for the corrected rules 3, 4, 6, and 19

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem false_of_arccosh_log_weight_residual_defined (env:String→ℝ) (gs:∀ g∈Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined FieldInterpretation.real (Function.update env "x" w) Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions[1]! ∈ Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions by simp [Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction])
  norm_num [Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact false_of_intValue_of_intValue_sub_half _ hj hk

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem arccosh_over_x_reduction_nonvacuous_at_sample :
    (∀ g∈Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleWithMNegativeTwo true true)) ∧
    (∀ᶠ u in 𝓝 (2:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo true true) "x" u) Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo true true) "x" 2) Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleWithMNegativeTwo]
  · filter_upwards [eventually_gt_nhds (by norm_num :(1:ℝ)<2)] with z lo
    have pos : 0<z := by linarith
    have q:0< -1+z^2 := by nlinarith [mul_pos (by linarith:0<z-1) (by linarith:0<z+1)]
    norm_num [Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,lo.le,pos.ne']
  · have av:0<1+Real.arcosh 2 := by linarith [Real.arcosh_nonneg (by norm_num : (1:ℝ)≤2)]
    norm_num [Rubi.rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,av.ne']

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real : Rubi.Section07_01_04.RealRuleAppliesAtTwo Rubi.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy (Rubi.Section07_01_04.inverseHyperbolicSampleAssignment (0) (1) (-1)) := by
  constructor
  · intro c hc
    simp only [Rubi.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
    all_goals sampleBounds

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real : Rubi.Section07_01_04.RealRuleAppliesAtTwo Rubi.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy (Rubi.Section07_01_04.inverseHyperbolicSampleAssignment (0) (1) (1)) := by
  constructor
  · intro c hc
    simp only [Rubi.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
    all_goals sampleBounds

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real : Rubi.Section07_01_04.RealRuleAppliesAtTwo Rubi.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy (Rubi.Section07_01_04.inverseHyperbolicSampleAssignment (-3) (1) (-1)) := by
  constructor
  · intro c hc
    simp only [Rubi.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
    all_goals sampleBounds

end

section
set_option linter.unusedSimpArgs false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem _root_.OSR.Rubi.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real : Rubi.Section07_01_04.RealRuleAppliesAtTwo Rubi.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy (Rubi.Section07_01_04.inverseHyperbolicSampleAssignment (-2) (1) (1)) := by
  constructor
  · intro c hc
    simp only [Rubi.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [Rubi.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Rubi.Section07_01_04.inverseHyperbolicSampleAssignment]
    all_goals sampleBounds

end

end OSR.Toolkit
