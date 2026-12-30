module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsForMovingWeightedCommonRoots
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The complete written range of the two weight charts

The branch is chosen by the slope of the first affine factor. Neither
chart excludes zero coefficient or divisor cases of the printed result.
The two statements concern the unchanged source and use no extra cuts.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

private def sample {K : Type} [Ring K] (s : String) : K :=
  if s = "e" ∨ s = "c" ∨ s = "g" then 0 else if s = "p" then -2 else 1

private theorem affine_real : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1+t := by
  have h : ContinuousAt (fun t : ℝ => 1+t) 1 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ t : ℂ in 𝓝 1, 1+t ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun t : ℂ => 1+t) 1 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    PowerExtension.complexWithHeads, Complex.cpow_natCast, Complex.cpow_neg_one,
    assignmentWithIntegralValues, List.lookup, List.head!] $[$loc]?)

/-- Every written local source point belongs to a weight-normalization chart. -/
theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted [] [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with t h
    real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff, h, h.ne']
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor, StationaryWeightedCommonRoots.v, StationaryWeightedCommonRoots.z, he]
    · refine ⟨rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization, AffineWeightPowerNormalization.cs, AffineWeightPowerNormalization.e,
        AffineWeightPowerNormalization.v, AffineWeightPowerNormalization.z, he]

/-- Every written local source point belongs to a weight-normalization chart. -/
theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted [] [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_complex] with t h
    read_complex [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff, h, Complex.slitPlane_ne_zero h]
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryFirstFactor, StationaryWeightedCommonRoots.v, StationaryWeightedCommonRoots.z, he]
    · refine ⟨rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormByAffineWeightNormalization, AffineWeightPowerNormalization.cs, AffineWeightPowerNormalization.e,
        AffineWeightPowerNormalization.v, AffineWeightPowerNormalization.z, he]

/-- Every written local source point belongs to a weight-normalization chart. -/
theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted [] [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with t h
    real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff, h, h.ne']
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor, StationaryWeightedCommonRoots.v, StationaryWeightedCommonRoots.z, he]
    · refine ⟨rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization, AffineWeightPowerNormalization.cs, AffineWeightPowerNormalization.e,
        AffineWeightPowerNormalization.v, AffineWeightPowerNormalization.z, he]

/-- Every written local source point belongs to a weight-normalization chart. -/
theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted [] [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_complex] with t h
    read_complex [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff, h, Complex.slitPlane_ne_zero h]
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAtStationaryFirstFactor, StationaryWeightedCommonRoots.v, StationaryWeightedCommonRoots.z, he]
    · refine ⟨rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormByAffineWeightNormalization, AffineWeightPowerNormalization.cs, AffineWeightPowerNormalization.e,
        AffineWeightPowerNormalization.v, AffineWeightPowerNormalization.z, he]

/-- Every written local source point belongs to a weight-normalization chart. -/
theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with t h
    real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff, h, h.ne']
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor, StationaryWeightedCommonRoots.v, StationaryWeightedCommonRoots.z, he]
    · refine ⟨rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization, AffineWeightPowerNormalization.cs, AffineWeightPowerNormalization.e,
        AffineWeightPowerNormalization.v, AffineWeightPowerNormalization.z, he]

/-- Every written local source point belongs to a weight-normalization chart. -/
theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_complex] with t h
    read_complex [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff, h, Complex.slitPlane_ne_zero h]
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryFirstFactor, StationaryWeightedCommonRoots.v, StationaryWeightedCommonRoots.z, he]
    · refine ⟨rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionByAffineWeightNormalization, AffineWeightPowerNormalization.cs, AffineWeightPowerNormalization.e,
        AffineWeightPowerNormalization.v, AffineWeightPowerNormalization.z, he]

/-- Every written local source point belongs to a weight-normalization chart. -/
theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted [] [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with t h
    real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff, h, h.ne']
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor, StationaryWeightedCommonRoots.v, StationaryWeightedCommonRoots.z, he]
    · refine ⟨rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization, AffineWeightPowerNormalization.cs, AffineWeightPowerNormalization.e,
        AffineWeightPowerNormalization.v, AffineWeightPowerNormalization.z, he]

/-- Every written local source point belongs to a weight-normalization chart. -/
theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted [] [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_complex] with t h
    read_complex [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff, h, Complex.slitPlane_ne_zero h]
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAtStationaryFirstFactor, StationaryWeightedCommonRoots.v, StationaryWeightedCommonRoots.z, he]
    · refine ⟨rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionByAffineWeightNormalization, AffineWeightPowerNormalization.cs, AffineWeightPowerNormalization.e,
        AffineWeightPowerNormalization.v, AffineWeightPowerNormalization.z, he]

/-- The written divisor vanishes, independent of residual integral values. -/
theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl  (sample : String → ℝ) 1 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with t h
    real_defined [r, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff, h, h.ne']
  · real_defined [r, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff, PowerExtension.real, List.head!]

/-- The written divisor vanishes, independent of residual integral values. -/
theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl  (sample : String → ℂ) 1 ?_ ?_ ?_
  · read_complex [r, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_complex] with t h
    read_complex [r, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff, h, Complex.slitPlane_ne_zero h]
  · read_complex [r, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedForm, sample, intValue?_eq_some_iff, PowerExtension.complex, List.head!]

/-- The written divisor vanishes, independent of residual integral values. -/
theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl  (sample : String → ℝ) 1 ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with t h
    real_defined [r, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff, h, h.ne']
  · real_defined [r, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff, PowerExtension.real, List.head!]

/-- The written divisor vanishes, independent of residual integral values. -/
theorem rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl  (sample : String → ℂ) 1 ?_ ?_ ?_
  · read_complex [r, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_complex] with t h
    read_complex [r, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff, h, Complex.slitPlane_ne_zero h]
  · read_complex [r, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_03Version4_16Rule025LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, sample, intValue?_eq_some_iff, PowerExtension.complex, List.head!]

/-- The written divisor vanishes, independent of residual integral values. -/
theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with t h
    real_defined [r, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff, h, h.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff, PowerExtension.real, List.head!]

/-- The written divisor vanishes, independent of residual integral values. -/
theorem rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction] at hi
    subst i; rfl
  · read_complex [r, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_complex] with t h
    read_complex [r, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff, h, Complex.slitPlane_ne_zero h]
  · intro Φ
    read_complex [r, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule026LinearPowerTimesLinearTimesQuadraticPowerReduction, sample, intValue?_eq_some_iff, PowerExtension.complex, List.head!]

/-- The written divisor vanishes, independent of residual integral values. -/
theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_real] with t h
    real_defined [r, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff, h, h.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff, PowerExtension.real, List.head!]

/-- The written divisor vanishes, independent of residual integral values. -/
theorem rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · read_complex [r, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff]
  · filter_upwards [affine_complex] with t h
    read_complex [r, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff, h, Complex.slitPlane_ne_zero h]
  · intro Φ
    read_complex [r, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_03Version4_16Rule027LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, sample, intValue?_eq_some_iff, PowerExtension.complex, List.head!]

end OSR.Rubi
