module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsConstantTermsOfTrinomialQuotients
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsOfExpansionsAtZeroDenominatorIntercept
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample Filter Topology

/-- The exact list selectors, without the extra restrictions in the result proof. -/
def rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten : CalculusRule :=
  { rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion with
    id := "integration.rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .int (.var "n"), .gt (.var "n") (.int 0), .gt (.var "p") (.int 0),
      .gt (.app2 .mul (.int (-1)) (.var "n")) (.var "m")] }

local notation "source" => rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten
local notation "zeroCase" => rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept
local notation "nonzeroCase" => rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder

private theorem sameSource : ∀ v ∈ [zeroCase, nonzeroCase],
    v.x = (source).x ∧ v.body = (source).body ∧ v.independent = (source).independent := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hv
    exact ⟨rfl, rfl, rfl⟩

/-- At zero denominator intercept the source itself forces the scales to be nonzero. -/
theorem rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants source [] [zeroCase, nonzeroCase] .real := by
  let env : String → ℝ := fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "n2" then 2 else 1
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [CoverageReading.real, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        PowerExtension.real, PowerExtension.realWithHeads, env]
    · apply eventually_near_one_of_half_lt_lt_two
      intro v hv _
      have hx : 0 < v := lt_trans (by norm_num) hv
      have hx2 : 0 < v ^ 2 := pow_pos hx _
      have hq : 0 < 1 + v ^ 2 := by positivity
      real_defined [CoverageReading.real, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, env,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.real,
        PowerExtension.realWithHeads, Function.update, intValue?_eq_some_iff, hx, hx.ne', hx2, hx2.ne', hq, hq.ne']
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "d") ?_ ?_
    · intro env t ht hd
      have cs := ht.1
      have hv := ht.2.self_of_nhds
      simp [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, CoverageReading.real, ConditionHoldsWithPowers, evalWithPowers] at cs
      have he : env "e" ≠ 0 := by
        intro h
        simp [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, CoverageReading.real, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.real,
          PowerExtension.realWithHeads, Function.update, hd, h, intValue?_eq_some_iff,
          Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hv
        exact hv.2.2.elim fun k hk => by
          have hneg : k = -1 := by exact_mod_cast hk.1.symm
          omega
      have hf : env "f" ≠ 0 := by
        intro h
        simp [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, CoverageReading.real, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.real,
          PowerExtension.realWithHeads, Function.update, h, intValue?_eq_some_iff,
          Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hv
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.real, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hd, he, hf] using cs.2.1
    · intro env t ht hd
      have cs := ht.1
      simp [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, CoverageReading.real, ConditionHoldsWithPowers, evalWithPowers] at cs
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.real, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder,
        rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hd] using And.intro cs.1 cs.2.1

/-- At zero denominator intercept the source itself forces the scales to be nonzero. -/
theorem rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants source [] [zeroCase, nonzeroCase] .complex := by
  let env : String → ℂ := fun s => if s = "d" then 0 else if s = "m" then -2 else if s = "n2" then 2 else 1
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [CoverageReading.complex, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        evalWithPowers, intValue?_eq_some_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
        PowerExtension.complex, PowerExtension.complexWithHeads, env]
    · have hx : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
      have hs (F : ℂ → ℂ) (hc : ContinuousAt F 1) (h1 : F 1 ∈ Complex.slitPlane) :
          ∀ᶠ v : ℂ in 𝓝 1, F v ∈ Complex.slitPlane := hc.eventually (Complex.isOpen_slitPlane.mem_nhds h1)
      have hx2 := hs (fun v => v ^ 2) (by fun_prop) (by simp)
      have hq := hs (fun v => 1 + v ^ 2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])
      filter_upwards [hx, hx2, hq] with v hx hx2 hq
      norm_num [CoverageReading.complex, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, env,
        HasValueOffCuts, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complex,
        PowerExtension.complexWithHeads, Function.update, evalWithPowers, intValue?_eq_some_iff, Complex.cpow_natCast,
        hx, hx2, hq, Complex.slitPlane_ne_zero hx]
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "d") ?_ ?_
    · intro env t ht hd
      have cs := ht.1
      have hv := ht.2.self_of_nhds
      simp [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, CoverageReading.complex, ConditionHoldsWithPrincipalValues, evalWithPowers] at cs
      have he : env "e" ≠ 0 := by
        intro h
        simp [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
          FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complex,
          PowerExtension.complexWithHeads, Function.update, hd, h, intValue?_eq_some_iff,
          Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hv
        exact hv.2.2.elim fun k hk => by
          have hneg : k = -1 := by exact_mod_cast hk.1.symm
          omega

      have hf : env "f" ≠ 0 := by

        intro h
        simp [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, CoverageReading.complex, HasValueOffCuts, evalWithPowers,
          FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complex,
          PowerExtension.complexWithHeads, Function.update, h, intValue?_eq_some_iff,
          Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hv
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.complex, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAtZeroDenominatorIntercept,
        ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hd, he, hf] using cs.2.1
    · intro env t ht hd
      have cs := ht.1
      simp [rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionAsWritten, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansion, CoverageReading.complex, ConditionHoldsWithPrincipalValues, evalWithPowers] at cs
      refine ⟨?_, ht.2⟩
      simpa [CoverageReading.complex, rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionWithIntegralMonomialOrder,
        rubi01_02_03_04Rule066XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hd] using And.intro cs.1 cs.2.1

end OSR.Rubi
