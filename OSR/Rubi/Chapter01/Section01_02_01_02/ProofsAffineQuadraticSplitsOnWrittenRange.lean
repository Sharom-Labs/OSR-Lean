module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsAtAffineQuadraticResonance
public import OSR.Toolkit.VariantCoverage

@[expose] public section

/-! The same affine-binomial split works at both kinds of weighted-order
resonance. It does not divide by the coefficient that separates the roots. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

private theorem affine_real_charts : ∀ᶠ u : ℝ in 𝓝 1, 0 < 1 + u ∧ 0 < 2 + 3 * u + u ^ 2 := by
  have hU := (show ContinuousAt (fun u : ℝ => 1 + u) 1 by fun_prop).eventually_mem
    (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) + 1 ∈ Set.Ioi 0))
  have hQ := (show ContinuousAt (fun u : ℝ => 2 + 3 * u + u ^ 2) 1 by fun_prop).eventually_mem
    (isOpen_Ioi.mem_nhds (by norm_num : (2 : ℝ) + 3 * 1 + 1 ^ 2 ∈ Set.Ioi 0))
  exact hU.and hQ

private theorem affine_complex_charts : ∀ᶠ u : ℂ in 𝓝 1,
    1 + u ∈ Complex.slitPlane ∧ 2 + 3 * u + u ^ 2 ∈ Complex.slitPlane := by
  have hU := (show ContinuousAt (fun u : ℂ => 1 + u) 1 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hQ := (show ContinuousAt (fun u : ℂ => 2 + 3 * u + u ^ 2) 1 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  exact hU.and hQ

private def affineSample {𝕜 : Type} [Field 𝕜] (m p : 𝕜) (k : String) : 𝕜 :=
  if k = "a" then 2 else if k = "b" then 3 else if k = "m" then m else if k = "p" then p else 1

/-- The release result with its written tests and no additional parameter guards. -/
def rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted.conditions.take 3
    excluded := []}

def rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten.heads : List HeadSemantics := []

/-- At `a = 2, b = 3, m = 3, p = -2`, other scalars one, the two source
bases are regular near one but the order divisor vanishes. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten.heads .real := by
  let r := rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := affineSample 3 (-2)
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction] at hi
    rcases hi with rfl
    rfl
  · real_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [affine_real_charts] with u hu
    obtain ⟨hU, hQ⟩ := hu
    real_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, b = 3, m = 3, p = -2`, other scalars one, the two source
bases are regular near one but the order divisor vanishes. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten.heads .complex := by
  let r := rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := affineSample 3 (-2)
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction] at hi
    rcases hi with rfl
    rfl
  · complex_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [affine_complex_charts] with u hu
    obtain ⟨hU, hQ⟩ := hu
    complex_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Lower the affine power and split its constant and linear terms. -/
def rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten
    (.left .factor (.pow (.app2 .add (binomial "a" "b" (.var "x"))
      (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) "d" "e" (.var "x") (.var "m")

def rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split needs no additional real condition or excluded point. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting_holds_real :
    rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split needs no additional complex condition or excluded point. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting_holds_complex :
    rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)


/-- The split covers every real point of the written source domain. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, affineSample 3 (-2), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [CoverageReading.real, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, affineSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    · filter_upwards [affine_real_charts] with u hu
      obtain ⟨hU, hQ⟩ := hu
      real_defined [CoverageReading.real, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, affineSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · intro E _ env t h
    exact ⟨rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- The split covers every complex point of the written source domain. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, affineSample 3 (-2), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [CoverageReading.complex, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, affineSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · filter_upwards [affine_complex_charts] with u hu
      obtain ⟨hU, hQ⟩ := hu
      complex_defined [CoverageReading.complex, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, affineSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · intro E _ env t h
    exact ⟨rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- The release result with its written tests and no additional parameter guards. -/
def rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := [rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction.conditions[0],
      .int (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)),
      .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))]
    excluded := []}

def rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten.heads : List HeadSemantics := []

/-- At `a = 2, b = 3, m = 2, p = -3`, other scalars one, the two source
bases are regular near one but the order divisor vanishes. -/
theorem rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten.heads .real := by
  let r := rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := affineSample 2 (-3)
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction] at hi
    rcases hi with rfl
    rfl
  · real_defined [r, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [affine_real_charts] with u hu
    obtain ⟨hU, hQ⟩ := hu
    real_defined [r, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, b = 3, m = 2, p = -3`, other scalars one, the two source
bases are regular near one but the order divisor vanishes. -/
theorem rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten.heads .complex := by
  let r := rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := affineSample 2 (-3)
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction] at hi
    rcases hi with rfl
    rfl
  · complex_defined [r, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [affine_complex_charts] with u hu
    obtain ⟨hU, hQ⟩ := hu
    complex_defined [r, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, env, affineSample, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Lower the affine power and split its constant and linear terms. -/
def rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten
    (.left .factor (.pow (.app2 .add (binomial "a" "b" (.var "x"))
      (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) "d" "e" (.var "x") (.var "m")

def rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split needs no additional real condition or excluded point. -/
theorem rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting_holds_real :
    rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split needs no additional complex condition or excluded point. -/
theorem rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting_holds_complex :
    rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)


/-- The split covers every real point of the written source domain. -/
theorem rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, affineSample 2 (-3), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · real_defined [CoverageReading.real, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, affineSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    · filter_upwards [affine_real_charts] with u hu
      obtain ⟨hU, hQ⟩ := hu
      real_defined [CoverageReading.real, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, affineSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · intro E _ env t h
    exact ⟨rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

/-- The split covers every complex point of the written source domain. -/
theorem rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, affineSample 2 (-3), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · complex_defined [CoverageReading.complex, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, affineSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
    · filter_upwards [affine_complex_charts] with u hu
      obtain ⟨hU, hQ⟩ := hu
      complex_defined [CoverageReading.complex, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReduction, affineSample,
        FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · intro E _ env t h
    exact ⟨rubi01_02_01_02Rule033LinearPowerTimesQuadraticPowerReductionAsWrittenByBinomialOrderSplitting, by simp, h.1, h.2⟩

end OSR.Rubi
