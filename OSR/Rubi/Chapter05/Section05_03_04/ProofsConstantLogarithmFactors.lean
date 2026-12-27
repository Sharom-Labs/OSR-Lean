module

public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules127To161OfLinearInLogOfQuadraticBinomialByReduction
public import OSR.Toolkit.ReciprocalCutInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexArctanDerivative
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Constant logarithm factors in inverse tangent reductions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Put the logarithm on its old cut and make the inverse-tangent power base one at `x=1`. -/
def constantLogAngleEnv (s : String) : ℂ :=
  if s = "g" then 0 else if s = "f" then -1 else if s = "a" then 1 - ComplexFunctions.arctan 1 else 1

/-- The source remains defined on a neighbourhood of the old excluded point. -/
def ConstantLogAngleInstance (r old : CalculusRule) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P constantLogAngleEnv c) ∧
  (∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update constantLogAngleEnv "x" x) r.body) ∧
  ¬ (∀ c ∈ old.conditions, ConditionHoldsWithPowers I P constantLogAngleEnv c)

private theorem constant_log_angle_near_one : ∀ᶠ x : ℂ in 𝓝 1,
    0 < x.re ∧ 0 < (1 + x^2).re ∧
    1 + x⁻¹ ^ 2 ∈ Complex.slitPlane ∧
    0 < (1 - ComplexFunctions.arctan 1 + ComplexFunctions.arctan x).re ∧
    0 < (1 - ComplexFunctions.arctan 1 + ComplexFunctions.arctan x⁻¹).re := by
  have hi : ContinuousAt (fun z : ℂ => z⁻¹) 1 := continuous_id.continuousAt.inv₀ one_ne_zero
  have hq : ContinuousAt (fun z : ℂ => (1 + z^2).re) 1 := by fun_prop
  have hqi : ContinuousAt (fun z : ℂ => 1 + z⁻¹ ^ 2) 1 := by fun_prop
  let A := ArctanDerivativeLaws.complex_with_heads reciprocalCutHeads
  have ha : ContinuousAt ComplexFunctions.arctan 1 := (A.arctan 1 (by
    change 1 + (1 : ℂ)^2 ∈ Complex.slitPlane
    norm_num [Complex.mem_slitPlane_iff])).continuousAt
  have hA : ContinuousAt (fun z : ℂ => (1 - ComplexFunctions.arctan 1 + ComplexFunctions.arctan z).re) 1 :=
    Complex.continuous_re.continuousAt.comp (continuousAt_const.add ha)
  have hAi : ContinuousAt (fun z : ℂ => (1 - ComplexFunctions.arctan 1 + ComplexFunctions.arctan z⁻¹).re) 1 :=
    (by simpa using hA : ContinuousAt (fun z : ℂ => (1 - ComplexFunctions.arctan 1 + ComplexFunctions.arctan z).re) ((1 : ℂ)⁻¹)).comp hi
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : 0 < (1 : ℂ).re)),
    hq.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < (1 + (1 : ℂ)^2).re)),
    hqi.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
    hA.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < (1 - ComplexFunctions.arctan 1 + ComplexFunctions.arctan 1).re)),
    hAi.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < (1 - ComplexFunctions.arctan 1 + ComplexFunctions.arctan ((1 : ℂ)⁻¹)).re))]
    with x h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

/-- Factor the constant logarithm without differentiating it or testing its cut. -/
def rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog : CalculusRule :=
  { rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction with
    id := "integration.rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog"
    result := .app2 .mul (.app1 .ln (.var "f")) (.var "I1")
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
    offCutComplex := []
    description := "Factor out a constant logarithm without a principal-cut test"
    conditions := [.eq (.var "g") (.int 0)] }

noncomputable def rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.heads : List HeadSemantics := []

theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.heads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  refine ⟨?_, ?_, ?_⟩ <;> first | tauto | ring

theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog_instance : ConstantLogAngleInstance rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction]
    norm_num [constantLogAngleEnv]
  · filter_upwards [constant_log_angle_near_one] with x hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
    simp only [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re] at h₂ h₃ h₄ h₅
    integral_cut_point_values [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction]
    norm_num [constantLogAngleEnv, Complex.ext_iff]
    norm_num [Complex.add_im, Complex.sub_re, Complex.ext_iff, inv_pow] at h₃ h₄ h₅
    have h0 : x.re = 0 → x.im ≠ 0 := fun h => ((ne_of_gt h₁) h).elim
    tauto
  · integral_cut_point_values [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionConstantLog, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReduction]
    norm_num [constantLogAngleEnv]

/-- Factor the constant logarithm without differentiating it or testing its cut. -/
def rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog : CalculusRule :=
  { rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy with
    id := "integration.rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog"
    result := .app2 .mul (.app1 .ln (.var "f")) (.var "I1")
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
    offCutComplex := []
    description := "Factor out a constant logarithm without a principal-cut test"
    conditions := [.eq (.var "g") (.int 0)] }

noncomputable def rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog.heads : List HeadSemantics := []

theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog.heads rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  refine ⟨?_, ?_, ?_⟩ <;> first | tauto | ring

theorem rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog_instance : ConstantLogAngleInstance rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy]
    norm_num [constantLogAngleEnv]
  · filter_upwards [constant_log_angle_near_one] with x hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
    simp only [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re] at h₂ h₃ h₄ h₅
    integral_cut_point_values [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy]
    norm_num [constantLogAngleEnv, Complex.ext_iff]
    norm_num [Complex.add_im, Complex.sub_re, Complex.ext_iff, inv_pow] at h₃ h₄ h₅
    have h0 : x.re = 0 → x.im ≠ 0 := fun h => ((ne_of_gt h₁) h).elim
    tauto
  · integral_cut_point_values [rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopyConstantLog, rubi05_03_04Rule127PowerOfLinearInArctanTimesLogOfLinearOverQuadraticBinomialReductionListCopy]
    norm_num [constantLogAngleEnv]

/-- Factor the constant logarithm without differentiating it or testing its cut. -/
def rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog : CalculusRule :=
  { rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected with
    id := "integration.rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog"
    result := .app2 .mul (.app1 .ln (.var "f")) (.var "I1")
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
    offCutComplex := []
    description := "Factor out a constant logarithm without a principal-cut test"
    conditions := [.eq (.var "g") (.int 0)] }

noncomputable def rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog.heads : List HeadSemantics := []

theorem rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog.heads rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  refine ⟨?_, ?_, ?_⟩ <;> first | tauto | ring

theorem rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog_instance : ConstantLogAngleInstance rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction]
    norm_num [constantLogAngleEnv]
  · filter_upwards [constant_log_angle_near_one] with x hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
    simp only [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re] at h₂ h₃ h₄ h₅
    simp only [rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected]
    integral_cut_point_values [rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction]
    norm_num [constantLogAngleEnv, Complex.ext_iff]
    norm_num [Complex.add_im, Complex.sub_re, Complex.ext_iff, inv_pow] at h₃ h₄ h₅
    have h0 : x.re = 0 → x.im ≠ 0 := fun h => ((ne_of_gt h₁) h).elim
    tauto
  · simp only [rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrected]
    integral_cut_point_values [rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReductionCorrectedConstantLog, rubi05_03_04Rule128PowerOfLinearInArccotTimesLogOfLinearOverQuadraticBinomialReduction]
    norm_num [constantLogAngleEnv]

/-- Factor the constant logarithm without differentiating it or testing its cut. -/
def rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog : CalculusRule :=
  { rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction with
    id := "integration.rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog"
    result := .app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.var "f")))) (.var "I1")
    integrals := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))]
    offCutComplex := []
    description := "Factor out a constant logarithm without a principal-cut test"
    conditions := [.eq (.var "g") (.int 0)] }

noncomputable def rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog.heads : List HeadSemantics := []

theorem rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog.heads rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog, rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  tauto

theorem rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog_instance : ConstantLogAngleInstance rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog, rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction]
    norm_num [constantLogAngleEnv]
  · filter_upwards [constant_log_angle_near_one] with x hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
    simp only [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re] at h₂ h₃ h₄ h₅
    integral_cut_point_values [rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog, rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction]
    norm_num [constantLogAngleEnv, Complex.ext_iff]
    norm_num [Complex.add_im, Complex.sub_re, Complex.ext_iff, inv_pow] at h₃ h₄ h₅
    have h0 : x.re = 0 → x.im ≠ 0 := fun h => ((ne_of_gt h₁) h).elim
    tauto
  · integral_cut_point_values [rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog, rubi05_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanReduction]
    norm_num [constantLogAngleEnv]

/-- Factor the constant logarithm without differentiating it or testing its cut. -/
def rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog : CalculusRule :=
  { rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction with
    id := "integration.rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog"
    result := .app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.var "f")))) (.var "I1")
    integrals := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))]
    offCutComplex := []
    description := "Factor out a constant logarithm without a principal-cut test"
    conditions := [.eq (.var "g") (.int 0)] }

noncomputable def rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog.heads : List HeadSemantics := []

theorem rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog.heads rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog, rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  tauto

theorem rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog_instance : ConstantLogAngleInstance rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog, rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction]
    norm_num [constantLogAngleEnv]
  · filter_upwards [constant_log_angle_near_one] with x hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
    simp only [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re] at h₂ h₃ h₄ h₅
    integral_cut_point_values [rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog, rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction]
    norm_num [constantLogAngleEnv, Complex.ext_iff]
    norm_num [Complex.add_im, Complex.sub_re, Complex.ext_iff, inv_pow] at h₃ h₄ h₅
    have h0 : x.re = 0 → x.im ≠ 0 := fun h => ((ne_of_gt h₁) h).elim
    tauto
  · integral_cut_point_values [rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog, rubi05_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccotReduction]
    norm_num [constantLogAngleEnv]

/-- Factor the constant logarithm without differentiating it or testing its cut. -/
def rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog : CalculusRule :=
  { rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction with
    id := "integration.rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog"
    result := .app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.var "f")))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))))]
    offCutComplex := []
    description := "Factor out a constant logarithm without a principal-cut test"
    conditions := [.eq (.var "g") (.int 0)] }

noncomputable def rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog.heads : List HeadSemantics := []

theorem rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog.heads rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog, rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  refine ⟨?_, ?_, ?_⟩ <;> first | tauto | ring

theorem rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog_instance : ConstantLogAngleInstance rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog, rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction]
    norm_num [constantLogAngleEnv]
  · filter_upwards [constant_log_angle_near_one] with x hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
    simp only [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re] at h₂ h₃ h₄ h₅
    integral_cut_point_values [rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog, rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction]
    norm_num [constantLogAngleEnv, Complex.ext_iff]
    norm_num [Complex.add_im, Complex.sub_re, Complex.ext_iff, inv_pow] at h₃ h₄ h₅
    have h0 : x.re = 0 → x.im ≠ 0 := fun h => ((ne_of_gt h₁) h).elim
    tauto
  · integral_cut_point_values [rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReductionConstantLog, rubi05_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanReduction]
    norm_num [constantLogAngleEnv]

/-- Factor the constant logarithm without differentiating it or testing its cut. -/
def rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog : CalculusRule :=
  { rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction with
    id := "integration.rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog"
    result := .app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.var "f")))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))]
    offCutComplex := []
    description := "Factor out a constant logarithm without a principal-cut test"
    conditions := [.eq (.var "g") (.int 0)] }

noncomputable def rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog.heads : List HeadSemantics := []

theorem rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog.heads rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog, rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  simp [assignmentWithIntegrals, exprValue, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at hF ⊢
  refine ⟨?_, ?_, ?_⟩ <;> first | tauto | ring

theorem rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog_instance : ConstantLogAngleInstance rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog, rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction]
    norm_num [constantLogAngleEnv]
  · filter_upwards [constant_log_angle_near_one] with x hx
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
    simp only [Complex.mem_slitPlane_iff, Complex.add_re, Complex.one_re] at h₂ h₃ h₄ h₅
    integral_cut_point_values [rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog, rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction]
    norm_num [constantLogAngleEnv, Complex.ext_iff]
    norm_num [Complex.add_im, Complex.sub_re, Complex.ext_iff, inv_pow] at h₃ h₄ h₅
    have h0 : x.re = 0 → x.im ≠ 0 := fun h => ((ne_of_gt h₁) h).elim
    tauto
  · integral_cut_point_values [rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReductionConstantLog, rubi05_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotReduction]
    norm_num [constantLogAngleEnv]

end OSR.Rubi
