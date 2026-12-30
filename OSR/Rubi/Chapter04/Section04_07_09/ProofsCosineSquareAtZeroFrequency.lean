module

public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules080To081OfXSquaredByReduction
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.NonzeroFactors
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the selector `a*c=d`, without restrictions inserted by matching. -/
def rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted : CalculusRule :=
  { rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction with
    id := "integration.rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted"
    conditions := rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction.conditions.take 1 }

/-- When `a=0`, the written relation forces `d=0`; the denominator is constant. -/
def rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency : CalculusRule :=
  { rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction with
    id := "integration.rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency"
    shape := .antideriv
    integrals := []
    conditions := [.eq (.var "a") (.int 0), .eq (.var "d") (.int 0)]
    result := .app2 .mul (.pow (.var "x") (.int 3))
      (.pow (.app2 .mul (.int 3) (.pow (.var "c") (.int 2))) (.int (-1))) }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem stationary_of_laws (L : InterpretationLaws I P) (hc0 : I.cos 0 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency.conditions
      rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency.body rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency.result := by
  intro env hc t hF
  have K := L.pow
  simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_two, K.pow_three, K.pow_neg_one] at hc hF ⊢
  obtain ⟨ha, hd⟩ := hc
  simp [ha, hd, hc0] at hF ⊢
  have h0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one (u := env "c" ^ 2)
    (hF.imp_left fun h => pow_ne_zero 2 h)
  refine ⟨.inl (fun h => h0 (by simp [h])), ?_⟩
  have h3 : (3 : 𝕜) ≠ 0 := by norm_num
  have H := ((hasDerivAt_id' t).fun_pow 3).mul_const (3 * env "c" ^ 2)⁻¹
  refine (show HasDerivAt (fun v => v ^ 3 * ((env "c" ^ 2)⁻¹ * 3⁻¹)) _ t from
    by simpa only [mul_inv_rev, id_eq] using H).congr_deriv ?_
  norm_num; field_simp

end

theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency_holds_real : rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency.HoldsForAllExponents .real :=
  stationary_of_laws (.real) Real.cos_zero

theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency_holds_complex : rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary_of_laws (.complex) Complex.cos_zero)

theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted_covered_by_variants_real :
    rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted.CoveredByVariants [] [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · let E : HeadInterpretation ℝ := HeadInterpretation.none
    refine ⟨E, fun v => if v = "c" then 1 else 0, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp only [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
      subst c
      norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
    · refine .of_forall fun v => ?_
      have K := PowerDerivativeLaws.realWithHeads E
      norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, CoverageReading.real, DefinedWithPowers, HasValueOffCuts,
        evalWithPowers, K.pow_two, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
  · intro E _ env t ⟨hc, ht⟩
    have K := PowerDerivativeLaws.realWithHeads E
    have he := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0))
      (by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction])
    simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at he
    have he' : env "a" * env "c" = env "d" := by linear_combination he
    by_cases hd : env "d" = 0
    · have hc0 : env "c" ≠ 0 := by
        intro h0
        have h := ht.self_of_nhds
        simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, CoverageReading.real, DefinedWithPowers,
          evalWithPowers, h0, hd, K.pow_two] at h
        exact K.ne_zero _ _ h rfl
      have ha : env "a" = 0 := (mul_eq_zero.mp (he'.trans hd)).resolve_right hc0
      refine ⟨rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency, by simp, ?_, ?_⟩
      · simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ha, hd]
      · exact ht
    · refine ⟨rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected, by simp, ?_, ?_⟩
      · simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate,
          CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, he, hd, K.pow_two]
      · exact ht

theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted_covered_by_variants_complex :
    rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted.CoveredByVariants [] [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · let E : HeadInterpretation ℂ := HeadInterpretation.none
    refine ⟨E, fun v => if v = "c" then 1 else 0, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp only [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
      subst c
      norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
    · refine .of_forall fun v => ?_
      have K := PowerDerivativeLaws.complexWithHeads E
      norm_num [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, CoverageReading.complex, DefinedWithPowers, HasValueOffCuts,
        evalWithPowers, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  · intro E _ env t ⟨hc, ht⟩
    have K := PowerDerivativeLaws.complexWithHeads E
    have he := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.int (-1)) (.var "d"))) (.int 0))
      (by simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction])
    simp [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] at he
    have he' : env "a" * env "c" = env "d" := by linear_combination he
    by_cases hd : env "d" = 0
    · have hc0 : env "c" ≠ 0 := by
        intro h0
        have h := ht.self_of_nhds
        simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, CoverageReading.complex, HasValueOffCuts,
          evalWithPowers, h0, hd, K.pow_two] at h
        exact K.ne_zero _ _ h rfl
      have ha : env "a" = 0 := (mul_eq_zero.mp (he'.trans hd)).resolve_right hc0
      refine ⟨rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency, by simp, ?_, ?_⟩
      · simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAtZeroFrequency, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, ha, hd]
      · exact ht
    · refine ⟨rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected, by simp, ?_, ?_⟩
      · simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrected, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionNondegenerateCorrectedTemplate,
          CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, he, hd, K.pow_two]
      · exact ht

/-- The printed equality admits `a=d=0, c=1`. At `x=1` the source is `x²`,
but the written result divides by `d² = 0`. -/
theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted_not_holds_real : ¬ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted.HoldsForAllExponents .real := by
  intro H
  let r := rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted
  let env : String → ℝ := fun k => if k = "c" then 1 else 0
  let K := (InterpretationLaws.real).pow
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ H
  · simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, r]
  · intro c hc
    simp only [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, r, List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
    subst c
    norm_num [r, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, K.pow_two, K.pow_neg_one, env, Function.update]
  · refine .of_forall fun v => ?_
    norm_num [r, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, K.pow_two, K.pow_neg_one, env, Function.update]
  · intro Φ
    norm_num [r, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, K.pow_two, K.pow_neg_one, env, Function.update, assignmentWithIntegralValues]
    exact fun h => (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr h)) rfl

/-- The printed equality admits `a=d=0, c=1`. At `x=1` the source is `x²`,
but the written result divides by `d² = 0`. -/
theorem rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted_not_holds_complex : ¬ rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted.HoldsForAllExponents .complex := by
  intro H
  let r := rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted
  let env : String → ℂ := fun k => if k = "c" then 1 else 0
  let K := (InterpretationLaws.complex).pow
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ H
  · simp [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, r]
  · intro c hc
    simp only [rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, r, List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
    subst c
    norm_num [r, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, HasValueOffCuts, ConditionHoldsWithPrincipalValues, DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, FieldInterpretation.complex, K.pow_two, K.pow_neg_one, env, Function.update]
  · refine .of_forall fun v => ?_
    norm_num [r, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, HasValueOffCuts, ConditionHoldsWithPrincipalValues, DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, FieldInterpretation.complex, K.pow_two, K.pow_neg_one, env, Function.update]
  · intro Φ
    norm_num [r, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReductionAsPrinted, rubi04_07_09Rule081XSquaredOverSquareOfSumOfCosAndXReduction, HasValueOffCuts, ConditionHoldsWithPrincipalValues, DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, FieldInterpretation.complex, K.pow_two, K.pow_neg_one, env, Function.update, assignmentWithIntegralValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex]

end OSR.Rubi
