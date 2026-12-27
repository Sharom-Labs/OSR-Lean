module

public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
public import OSR.Rule
public import OSR.Toolkit.SampleValues
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues

@[expose] public section
noncomputable section

/-! # Section 5.1.4, about the statements of its rules: where rules 9 and 10 apply

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem false_of_arcsin_log_weight_residual_defined (env:String→ℝ) (gs:∀ g∈Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined FieldInterpretation.real (Function.update env "x" w) Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions[1]! ∈ Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions by simp [Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction])
  norm_num [Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact false_of_intValue_of_intValue_sub_half _ hj hk

end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem arcsin_over_x_reduction_applies_near_half :
    (∀ g∈Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) "x" u) Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) "x" (1/2)) Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleWithMNegativeTwo]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arcsin (1/2) := by linarith [Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ)≤1/2)]
    norm_num [Rubi.rubi05_01_04Rule009QuadraticBinomialPowerTimesLinearInArcsinOverXReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,av.ne']

end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem false_of_arccos_log_weight_residual_defined (env:String→ℝ) (gs:∀ g∈Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions,g.Holds .real env)
    (w:ℝ) (H:Defined FieldInterpretation.real (Function.update env "x" w) Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.integrals[0]!.2) : False := by
  have g1:=gs _ (show Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions[1]! ∈ Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions by simp [Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction])
  norm_num [Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1 H
  obtain ⟨j,hj⟩:=g1
  have J:∃ k,intValue? (env "p"+ -(1/2))=some k := by grind
  obtain ⟨k,hk⟩:=J
  exact false_of_intValue_of_intValue_sub_half _ hj hk

end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

theorem arccos_over_x_reduction_applies_near_half :
    (∀ g∈Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false)) ∧
    (∀ᶠ u in 𝓝 ((1/2):ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) "x" u) Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleWithMNegativeTwo false false) "x" (1/2)) Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleWithMNegativeTwo]
  · filter_upwards [eventually_gt_nhds (by norm_num :(0:ℝ)<1/2),eventually_lt_nhds (by norm_num :(1/2:ℝ)<1)] with z lo hi
    have a1:|z|≤1 := abs_le.mpr ⟨by linarith,hi.le⟩
    have l:(-1:ℝ)≤z := by linarith
    norm_num [Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,lo.ne',hi.le,a1,l,sq_nonneg]
  · have av:0<1+Real.arccos (1/2) := by linarith [Real.arccos_nonneg (1/2)]
    norm_num [Rubi.rubi05_01_04Rule010QuadraticBinomialPowerTimesLinearInArccosOverXReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleWithMNegativeTwo,av.ne']

end

end OSR.Toolkit
