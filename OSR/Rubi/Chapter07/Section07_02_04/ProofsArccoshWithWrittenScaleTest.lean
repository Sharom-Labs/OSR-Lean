module

public import OSR.Rubi.Chapter07.Section07_02_04.ProofsRules045To055OfXPowerAndPowerOfLinearInArccosh
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The written selectors do not ask for a separate nonzero affine scale. -/
def rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionAsPrinted : CalculusRule :=
  { rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate with
    id := "integration.rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionAsPrinted"
    conditions := rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate.conditions.take 3 }

theorem rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionAsPrinted_covered_by_variants_complex :
    rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionAsPrinted.CoveredByVariants [] [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate] .complex := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · let E := HeadInterpretation.none (α := ℂ)
    have K := PowerDerivativeLaws.complexWithHeads E
    have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    refine ⟨E, fun _ => 1, 2, by simp [HeadInterpretation.Admits], ?_⟩
    constructor
    · norm_num [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionAsPrinted, rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, CoverageReading.complex,
        HasValueOffCuts, evalWithPowers, ConditionHoldsWithPrincipalValues, K.pow_two, i2]
    · have hn : ∀ᶠ v in 𝓝 (2 : ℂ), v - 1 ∈ Complex.slitPlane :=
        (show ContinuousAt (fun v : ℂ => v-1) 2 by fun_prop).eventually
          (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
      filter_upwards [hn] with v hv
      have hp : v ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hv ⊢
        rcases hv with h | h
        · left; change 0 < _ - 1 at h; linarith
        · right; simpa using h
      simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionAsPrinted, rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, CoverageReading.complex,
        HasValueOffCuts, evalWithPowers, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        Expr.variesWith, Expr.varList, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, i2, hv]
      exact Or.inl hp
  · intro E _ env t ⟨hc, ht⟩
    have K := PowerDerivativeLaws.complexWithHeads E
    have hv := ht.self_of_nhds
    simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionAsPrinted, rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, CoverageReading.complex,
      HasValueOffCuts, evalWithPowers, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Expr.variesWith, Expr.varList] at hv
    have hf : env "f" ≠ 0 := fun h => K.ne_zero _ _ hv.1 (by simp [h])
    have hm := hc (.ne (.var "m") (.int (-1))) (by simp [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionAsPrinted, rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate])
    simp [CoverageReading.complex, HasValueOffCuts, evalWithPowers, ConditionHoldsWithPrincipalValues] at hm
    have hm' : env "m" + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
    refine ⟨rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, by simp, ?_, ht⟩
    intro c h
    by_cases hd : c = .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)
    · subst c
      simp [CoverageReading.complex, HasValueOffCuts, evalWithPowers, ConditionHoldsWithPrincipalValues, hf, hm']
    · apply hc c
      simpa [rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionAsPrinted, rubi07_02_04Rule049XPowerTimesQuadraticBinomialTimesLinearInArccoshReductionNondegenerate, hd] using h

end OSR.Rubi
