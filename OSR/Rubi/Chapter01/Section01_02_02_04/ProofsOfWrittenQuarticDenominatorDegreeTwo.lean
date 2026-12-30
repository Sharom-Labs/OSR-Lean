module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsForDegenerateQuadraticDenominators
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsWeightedQuarticQuotientExactScale
public import OSR.Toolkit.VariantCoverage
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written domain at the quadratic-denominator degeneracies

The witness has `d=0`, all other coefficients one, `p=1` and `m=-3`.
The input is regular at `x=1`, but the literal first coefficient divides
by zero, regardless of the values of the residual primitives.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology
open OSR.Toolkit.QuadraticDenominatorDegeneracies (guards)

private def exampleEnv {K : Type} [Ring K] (s : String) : K :=
  if s = "d" then 0 else if s = "m" then -3 else 1

private theorem example_real : ∀ᶠ x : ℝ in 𝓝 1,
    (0 < x) ∧ (0 < 1 + x ^ 2 + x ^ 4) ∧ (0 < 1 + x ^ 4) := by
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
  exact ⟨hx, by positivity, by positivity⟩

private theorem example_complex : ∀ᶠ x : ℂ in 𝓝 1,
    x ∈ Complex.slitPlane ∧ 1 + x ^ 2 + x ^ 4 ∈ Complex.slitPlane ∧ 1 + x ^ 4 ∈ Complex.slitPlane := by
  have pol : ContinuousAt (fun x : ℂ => 1 + x ^ 2 + x ^ 4) 1 := by fun_prop
  have bin : ContinuousAt (fun x : ℂ => 1 + x ^ 4) 1 := by fun_prop
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show (1 : ℂ) ∈ Complex.slitPlane by simp),
    pol.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
    bin.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with x hx hp hb
  exact ⟨hx, hp, hb⟩

private theorem real_pow_four (u : ℝ) : PowerExtension.real.pow u 4 = u^4 := Real.rpow_natCast u 4

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    PowerExtension.complexWithHeads, Complex.cpow_natCast, Complex.cpow_neg_one,
    assignmentWithIntegralValues, List.lookup, List.head!, $ts,*])

/-- The literal reciprocal of the coefficient has no value on this regular real source. -/
theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (exampleEnv : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    simp [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, r] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r]
  · filter_upwards [example_real] with v hv
    obtain ⟨hx, hp, hb⟩ := hv
    have hx2 : v ^ 2 ≠ 0 := pow_ne_zero _ hx.ne'
    real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r, hx, hp, hb, hx.ne', hp.ne', hb.ne', hx2, Real.rpow_natCast]
  · intro Φ
    real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r, intValue?_eq_some_iff, PowerExtension.real, List.head!]

/-- The selected formula always applies at the original source point. -/
theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale] .real := by
  refine ⟨by simp, ?_, ⟨.none, (exampleEnv : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv]
  · filter_upwards [example_real] with v hv
    obtain ⟨hx, hp, hb⟩ := hv
    have hx2 : v ^ 2 ≠ 0 := pow_ne_zero _ hx.ne'
    real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv, hx, hp, hb, hx.ne', hp.ne', hb.ne', hx2, Real.rpow_natCast]
  · intro E _ env t ht
    by_cases hd : env "d" = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, guards, hd, FieldInterpretation.withHeadInterpretation]
    · by_cases he : env "e" = 0
      · refine ⟨rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, by simp, ?_, ht.2⟩
        real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, guards, he, FieldInterpretation.withHeadInterpretation]
      · refine ⟨rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale, by simp, ?_, ht.2⟩
        real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale, hd, he, FieldInterpretation.withHeadInterpretation]

/-- The literal reciprocal of the coefficient has no value on this regular complex source. -/
theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (exampleEnv : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    simp [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, r] at hi
    rcases hi with rfl | rfl <;> rfl
  · read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r]
  · filter_upwards [example_complex] with v hv
    obtain ⟨hx, hp, hb⟩ := hv
    have hn := Complex.slitPlane_ne_zero hx
    have hx2 : v ^ 2 ≠ 0 := pow_ne_zero _ hn
    read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r, hx, hp, hb, hn, hx2, Complex.slitPlane_ne_zero hp, Complex.slitPlane_ne_zero hb]
  · intro Φ
    read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r, intValue?_eq_some_iff, PowerExtension.complex, List.head!]

/-- The selected formula always applies at the original source point. -/
theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (exampleEnv : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv]
  · filter_upwards [example_complex] with v hv
    obtain ⟨hx, hp, hb⟩ := hv
    have hn := Complex.slitPlane_ne_zero hx
    have hx2 : v ^ 2 ≠ 0 := pow_ne_zero _ hn
    read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, exampleEnv, hx, hp, hb, hn, hx2, Complex.slitPlane_ne_zero hp, Complex.slitPlane_ne_zero hb]
  · intro E _ env t ht
    by_cases hd : env "d" = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, by simp, ?_, ht.2⟩
      read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, guards, hd, FieldInterpretation.withHeadInterpretation]
    · by_cases he : env "e" = 0
      · refine ⟨rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, by simp, ?_, ht.2⟩
        read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, guards, he, FieldInterpretation.withHeadInterpretation]
      · refine ⟨rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale, by simp, ?_, ht.2⟩
        read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale, hd, he, FieldInterpretation.withHeadInterpretation]

/-- The literal reciprocal of the coefficient has no value on this regular real source. -/
theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (exampleEnv : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    simp [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, r] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r]
  · filter_upwards [example_real] with v hv
    obtain ⟨hx, hp, hb⟩ := hv
    have hx2 : v ^ 2 ≠ 0 := pow_ne_zero _ hx.ne'
    real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r, hx, hp, hb, hx.ne', hp.ne', hb.ne', hx2, Real.rpow_natCast]
  · intro Φ
    real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r, intValue?_eq_some_iff, PowerExtension.real, List.head!]

/-- The selected formula always applies at the original source point. -/
theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale] .real := by
  refine ⟨by simp, ?_, ⟨.none, (exampleEnv : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv]
  · filter_upwards [example_real] with v hv
    obtain ⟨hx, hp, hb⟩ := hv
    have hx2 : v ^ 2 ≠ 0 := pow_ne_zero _ hx.ne'
    real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv, hx, hp, hb, hx.ne', hp.ne', hb.ne', hx2, Real.rpow_natCast]
  · intro E _ env t ht
    by_cases hd : env "d" = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, guards, hd, FieldInterpretation.withHeadInterpretation]
    · by_cases he : env "e" = 0
      · refine ⟨rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, by simp, ?_, ht.2⟩
        real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, guards, he, FieldInterpretation.withHeadInterpretation]
      · refine ⟨rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale, by simp, ?_, ht.2⟩
        real_defined [real_pow_four, quarticSourceWithSelectors, degenerateQuarticDiscriminant, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale, hd, he, FieldInterpretation.withHeadInterpretation]

/-- The literal reciprocal of the coefficient has no value on this regular complex source. -/
theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (exampleEnv : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    simp [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, r] at hi
    rcases hi with rfl | rfl <;> rfl
  · read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r]
  · filter_upwards [example_complex] with v hv
    obtain ⟨hx, hp, hb⟩ := hv
    have hn := Complex.slitPlane_ne_zero hx
    have hx2 : v ^ 2 ≠ 0 := pow_ne_zero _ hn
    read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r, hx, hp, hb, hn, hx2, Complex.slitPlane_ne_zero hp, Complex.slitPlane_ne_zero hb]
  · intro Φ
    read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv, r, intValue?_eq_some_iff, PowerExtension.complex, List.head!]

/-- The selected formula always applies at the original source point. -/
theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (exampleEnv : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv]
  · filter_upwards [example_complex] with v hv
    obtain ⟨hx, hp, hb⟩ := hv
    have hn := Complex.slitPlane_ne_zero hx
    have hx2 : v ^ 2 ≠ 0 := pow_ne_zero _ hn
    read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, exampleEnv, hx, hp, hb, hn, hx2, Complex.slitPlane_ne_zero hp, Complex.slitPlane_ne_zero hb]
  · intro E _ env t ht
    by_cases hd : env "d" = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, by simp, ?_, ht.2⟩
      read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtZeroDenominatorIntercept, guards, hd, FieldInterpretation.withHeadInterpretation]
    · by_cases he : env "e" = 0
      · refine ⟨rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, by simp, ?_, ht.2⟩
        read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantDenominator, guards, he, FieldInterpretation.withHeadInterpretation]
      · refine ⟨rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale, by simp, ?_, ht.2⟩
        read_complex [quarticSourceWithSelectors, degenerateQuarticDiscriminant, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale, hd, he, FieldInterpretation.withHeadInterpretation]

end OSR.Rubi
