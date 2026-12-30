module

public import OSR.Toolkit.VariantCoverage
public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsAtZeroQuadraticIntercept
public import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm

@[expose] public section

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower Filter Topology

local notation "source" => rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm
local notation "atZero" => rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept
local notation "nonzero" => rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormNondegenerate

private theorem sameSource : ∀ v ∈ [atZero, nonzero],
    v.x = (source).x ∧ v.body = (source).body ∧ v.independent = (source).independent := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨rfl, rfl, rfl⟩
  · obtain rfl := List.mem_singleton.mp hv
    exact ⟨rfl, rfl, rfl⟩

private def exampleEnv {𝕜 : Type} [Field 𝕜] (s : String) : 𝕜 :=
  if s = "p" then -3 / 2 else if s = "d" then 0 else 1

/-- The zero- and nonzero-intercept primitives cover the written product of quadratics. -/
theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm_covered_by_variants_real :
    CalculusRule.CoveredByVariants source [] [atZero, nonzero] .real := by
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, exampleEnv, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [CoverageReading.real, rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm, exampleEnv, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    · refine Eventually.of_forall fun x => ?_
      have hx : 0 < 1 + x ^ 2 := by positivity
      simp [CoverageReading.real, rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm, exampleEnv, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
        Function.update_of_ne, intValue?_eq_some_iff, hx, ne_of_gt hx]
      exact Or.inl ⟨2, by norm_num, by norm_num⟩
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "a") ?_ ?_
    · intro env t ht hz
      refine ⟨fun c hm => (List.mem_cons.mp hm).elim (fun he => ?_) (ht.1 c), ht.2⟩
      subst c
      simpa [CoverageReading.real, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using hz
    · intro env t ht hn
      refine ⟨fun c hm => (List.mem_append.mp hm).elim (ht.1 c) (fun h => ?_), ht.2⟩
      obtain rfl := List.mem_singleton.mp h
      simpa [CoverageReading.real, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using hn

/-- The same intercept split covers the source on its principal branches. -/
theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm_covered_by_variants_complex :
    CalculusRule.CoveredByVariants source [] [atZero, nonzero] .complex := by
  refine ⟨by simp, sameSource, ?_, ?_⟩
  · refine ⟨HeadInterpretation.none, exampleEnv, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · norm_num [CoverageReading.complex, rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm, exampleEnv, ConditionHoldsWithPrincipalValues,
        HasValueOffCuts, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
    · have hcont : ContinuousAt (fun x : ℂ => 1 + x ^ 2) 1 :=
        continuousAt_const.add (continuousAt_id.pow 2)
      have hpos : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ^ 2 ∈ Complex.slitPlane :=
        hcont (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane]))
      filter_upwards [hpos] with x hx
      simp [CoverageReading.complex, rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm, exampleEnv, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
        Function.update_of_ne, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.closed,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, hx]
      exact Or.inl ⟨2, by norm_num, by norm_num⟩
  · intro E _
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "a") ?_ ?_
    · intro env t ht hz
      refine ⟨fun c hm => (List.mem_cons.mp hm).elim (fun he => ?_) (ht.1 c), ht.2⟩
      subst c
      simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, evalWithPowers, HasValueOffCuts] using hz
    · intro env t ht hn
      refine ⟨fun c hm => (List.mem_append.mp hm).elim (ht.1 c) (fun h => ?_), ht.2⟩
      obtain rfl := List.mem_singleton.mp h
      simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, evalWithPowers, HasValueOffCuts] using hn

end OSR.Rubi
