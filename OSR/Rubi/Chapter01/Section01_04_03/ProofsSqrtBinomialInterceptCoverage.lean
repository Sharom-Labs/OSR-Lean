module
public import OSR.Toolkit.VariantCoverage
public import OSR.Rubi.Chapter01.Section01_04_03.ProofsRules001To027ByExpansion
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def originSample {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "a" then 0 else if s = "p" then 2 else 1

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion_covered_by_variants_real :
    rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion.CoveredByVariants [] [rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · refine ⟨.none, originSample, (1 : ℝ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp only [rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [CoverageReading.real, originSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
          ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
          evalWithPowers, intValue?_eq_some_iff, PowerExtension.realWithHeads, PowerExtension.real,
          PowerExtension.complexWithHeads, PowerExtension.complex, Real.rpow_two, Complex.cpow_two]
    · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
      have hs : Real.sqrt (v ^ 2) = v := Real.sqrt_sq hv.le
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, originSample, FieldInterpretation.real,
        Real.rpow_two, intValue?_eq_some_iff, hv, hv.ne', hs, show v + v ≠ 0 by positivity]
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "a")
    · intro env t h hz
      refine ⟨?_, h.2⟩
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact h.1 c hc
      · simp only [List.mem_singleton] at hc
        subst c
        simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
          HasValueOffCuts, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hz]
    · intro env t h hn
      refine ⟨?_, h.2⟩
      intro c hc
      have hm : c ∈ rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion.conditions ++ [.ne (.var "a") (.int 0)] := hc
      rcases List.mem_append.mp hm with hc | hc
      · exact h.1 c hc
      · simp only [List.mem_singleton] at hc
        subst c
        simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
          HasValueOffCuts, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hn]

theorem rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion_covered_by_variants_complex :
    rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion.CoveredByVariants [] [rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionAtZeroIntercept, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansionNondegenerate] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · refine ⟨.none, originSample, (1 : ℂ), by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp only [rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [CoverageReading.complex, originSample, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
          ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
          evalWithPowers, intValue?_eq_some_iff, PowerExtension.realWithHeads, PowerExtension.real,
          PowerExtension.complexWithHeads, PowerExtension.complex, Real.rpow_two, Complex.cpow_two]
    · have hn : ∀ᶠ v : ℂ in 𝓝 1, 0 < v.re :=
        Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
      have hcont : ContinuousAt (fun v : ℂ => v ^ 2) 1 := by fun_prop
      have hp : ∀ᶠ v : ℂ in 𝓝 1, v ^ 2 ∈ Complex.slitPlane :=
        hcont.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
      have hsqrt : ContinuousAt ComplexFunctions.sqrt ((1 : ℂ) ^ 2) :=
        continuousAt_cpow_const (b := (2 : ℂ)⁻¹) (by simp)
      have hsum : ContinuousAt (fun v : ℂ => v + ComplexFunctions.sqrt (v ^ 2)) 1 :=
        continuousAt_id.add (hsqrt.comp (g := ComplexFunctions.sqrt) (f := fun z : ℂ => z ^ 2) (x := 1) hcont)
      have he : ∀ᶠ v : ℂ in 𝓝 1, v + ComplexFunctions.sqrt (v ^ 2) ≠ 0 :=
        hsum.eventually_ne (by simp [complex_sqrt_one])
      filter_upwards [hn, hp, he] with v hv hp hz
      have hs : v ∈ Complex.slitPlane := Or.inl hv
      norm_num [CoverageReading.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion, originSample, FieldInterpretation.complex,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, intValue?_eq_some_iff, Complex.cpow_two,
        PrincipalDomain.complex, PowerExtension.complex, hs, hp, hz, Function.update, Expr.variesWith,
        Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles]
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "a")
    · intro env t h hz
      refine ⟨?_, h.2⟩
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact h.1 c hc
      · simp only [List.mem_singleton] at hc
        subst c
        simp [CoverageReading.complex, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
          HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, hz]
    · intro env t h hn
      refine ⟨?_, h.2⟩
      intro c hc
      have hm : c ∈ rubi01_04_03Rule004FunctionOverSumOfXPowerAndSqrtBinomialExpansion.conditions ++ [.ne (.var "a") (.int 0)] := hc
      rcases List.mem_append.mp hm with hc | hc
      · exact h.1 c hc
      · simp only [List.mem_singleton] at hc
        subst c
        simp [CoverageReading.complex, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
          HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, hn]

end OSR.Rubi
