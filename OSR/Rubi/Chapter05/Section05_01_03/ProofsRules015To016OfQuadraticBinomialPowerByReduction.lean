module

public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.SampleValues
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section05_01_03.false_of_arcsin_raise_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals[1]!.2) : False := by
  norm_num [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inl hb)

theorem Section05_01_03.arcsin_power_raising_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) "x" u) rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) "x" 0) rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_not_holds_real_integer_exponents : ¬ rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) 0 Section05_01_03.arcsin_power_raising_reduction_applies_at_zero.1 Section05_01_03.arcsin_power_raising_reduction_applies_at_zero.2.1
  exact ⟨rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals[1]!, by simp [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction],Section05_01_03.false_of_arcsin_raise_power_residual_defined _ 0 0 Section05_01_03.arcsin_power_raising_reduction_applies_at_zero.2.1.self_of_nhds⟩

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section05_01_03.false_of_arccos_raise_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals[1]!.2) : False := by
  norm_num [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inl hb)

theorem Section05_01_03.arccos_power_raising_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) "x" u) rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) "x" 0) rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary];positivity

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_not_holds_real_integer_exponents : ¬ rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false true) 0 Section05_01_03.arccos_power_raising_reduction_applies_at_zero.1 Section05_01_03.arccos_power_raising_reduction_applies_at_zero.2.1
  exact ⟨rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals[1]!, by simp [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction],Section05_01_03.false_of_arccos_raise_power_residual_defined _ 0 0 Section05_01_03.arccos_power_raising_reduction_applies_at_zero.2.1.self_of_nhds⟩

end

end OSR.Rubi
