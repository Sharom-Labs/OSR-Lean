module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsForSlopeNormalizedQuadraticWeights
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The written range of the 4.16.1 weighted quadratic splits

When the linear weight has zero intercept, the printed residual divides
by that intercept. The input is regular at the witness. Integral orders
use the slope-normalized split when the weight moves, and the stationary
chart otherwise. The `p=-1` side of the written disjunction is integral.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.AffineWeightedQuadraticSplit

private def sample {K : Type} [Ring K] (s : String) : K :=
  if s = "f" ∨ s = "a" then 0 else if s = "p" then -1 else 1

private theorem around_real : ∀ᶠ t : ℝ in 𝓝 1, (0 < 1+t) ∧ (0 < t+t^2) ∧ (0 < t^2) := by
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  have ht' : 0 < t := ht
  exact ⟨by positivity, by positivity, by positivity⟩

private theorem around_complex : ∀ᶠ t : ℂ in 𝓝 1,
    1+t ∈ Complex.slitPlane ∧ t+t^2 ∈ Complex.slitPlane ∧ t^2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun t : ℂ => 1+t) 1 := by fun_prop
  have h' : ContinuousAt (fun t : ℂ => t+t^2) 1 := by fun_prop
  have h'' : ContinuousAt (fun t : ℂ => t^2) 1 := by fun_prop
  filter_upwards [h.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
    h'.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
    h''.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with t ht hq hd
  exact ⟨ht, hq, hd⟩

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    PowerExtension.complexWithHeads, Complex.cpow_natCast, Complex.cpow_neg_one,
    assignmentWithIntegralValues, List.lookup, List.head!] $[$loc]?)

/-- The written residual evaluates `1/f` at an otherwise regular point. -/
theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl (sample : String → ℝ) 1 ?_ ?_
    ("I1", r.integrals.head!.2) ?_ ?_
  · real_defined [r, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff]
  · filter_upwards [around_real] with t ht
    obtain ⟨hA, hQ, hB⟩ := ht
    real_defined [r, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, hA, hQ, hB, hA.ne', hQ.ne', hB.ne', Real.rpow_natCast]
  · simp [r, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting]
  · real_defined [r, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, List.head!, PowerExtension.real]

/-- The constant and moving weights cover the whole written source range. -/
theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted [] [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff]
  · filter_upwards [around_real] with t ht
    obtain ⟨hA, hQ, hB⟩ := ht
    real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, hA, hQ, hB, hA.ne', hQ.ne', hB.ne', Real.rpow_natCast]
  · intro E _ env t ht
    have hr := ht.1 (root true) (by simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted])
    have hi := ht.1 (.int p) (by simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted])
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight, stationaryTests, g, v, z, hg]
    · refine ⟨rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor, by simp, ?_, ht.2⟩
      simp only [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor, movingTests, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, false_implies, implies_true, and_true]
      exact ⟨hr, by real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, g, v, z, hg], hi⟩

/-- The written residual evaluates `1/f` at an otherwise regular point. -/
theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl (sample : String → ℂ) 1 ?_ ?_
    ("I1", r.integrals.head!.2) ?_ ?_
  · read_complex [r, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with t ht
    obtain ⟨hA, hQ, hB⟩ := ht
    read_complex [r, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, hA, hQ, hB, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hB]
  · simp [r, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting]
  · read_complex [r, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, List.head!, PowerExtension.complex]

/-- The constant and moving weights cover the whole written source range. -/
theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted [] [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with t ht
    obtain ⟨hA, hQ, hB⟩ := ht
    read_complex [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, hA, hQ, hB, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hB]
  · intro E _ env t ht
    have hr := ht.1 (root true) (by simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted])
    have hi := ht.1 (.int p) (by simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAsPrinted])
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingAtStationaryLinearWeight, stationaryTests, g, v, z, hg]
    · refine ⟨rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor, by simp, ?_, ht.2⟩
      simp only [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingWithSlopeNormalizedFactor, movingTests, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, false_implies, implies_true, and_true]
      exact ⟨hr, by read_complex [g, v, z, hg], hi⟩

/-- The written residual evaluates `1/f` at an otherwise regular point. -/
theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl (sample : String → ℝ) 1 ?_ ?_
    ("I1", r.integrals.head!.2) ?_ ?_
  · real_defined [r, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff]
  · filter_upwards [around_real] with t ht
    obtain ⟨hA, hQ, hB⟩ := ht
    real_defined [r, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, hA, hQ, hB, hA.ne', hQ.ne', hB.ne', Real.rpow_natCast]
  · simp [r, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting]
  · real_defined [r, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, List.head!, PowerExtension.real]

/-- The constant and moving weights cover the whole written source range. -/
theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted [] [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff]
  · filter_upwards [around_real] with t ht
    obtain ⟨hA, hQ, hB⟩ := ht
    real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, hA, hQ, hB, hA.ne', hQ.ne', hB.ne', Real.rpow_natCast]
  · intro E _ env t ht
    have hr := ht.1 (root false) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted])
    have hi := ht.1 (.or (.int p) (.eq p (z (-1)))) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted])
    have hp : ConditionHoldsWithPowers
        (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        env (.int p) := by
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, ConditionHoldsWithPowers, p, v, z, intValue?_eq_some_iff] at hi ⊢
      rcases hi with h | h
      · exact h
      · exact ⟨-1, (FieldInterpretation.real.toInt?_eq _ _).2 (by simpa using h)⟩
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight, by simp, ?_, ht.2⟩
      real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight, stationaryTests, g, v, z, hg]
    · refine ⟨rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor, by simp, ?_, ht.2⟩
      simp only [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor, movingTests, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, false_implies, implies_true, and_true]
      exact ⟨hr, by real_defined [CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, g, v, z, hg], hp⟩

/-- The written residual evaluates `1/f` at an otherwise regular point. -/
theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl (sample : String → ℂ) 1 ?_ ?_
    ("I1", r.integrals.head!.2) ?_ ?_
  · read_complex [r, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with t ht
    obtain ⟨hA, hQ, hB⟩ := ht
    read_complex [r, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, hA, hQ, hB, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hB]
  · simp [r, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting]
  · read_complex [r, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, List.head!, PowerExtension.complex]

/-- The constant and moving weights cover the whole written source range. -/
theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted [] [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with t ht
    obtain ⟨hA, hQ, hB⟩ := ht
    read_complex [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, sample, root, disc, a, b, c, f, g, p, z, v, add, mul, squareExpr, intValue?_eq_some_iff, hA, hQ, hB, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hB]
  · intro E _ env t ht
    have hr := ht.1 (root false) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted])
    have hi := ht.1 (.or (.int p) (.eq p (z (-1)))) (by simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAsPrinted])
    have hp : ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex env (.int p) := by
      read_complex [ConditionHoldsWithPowers, p, v, z, intValue?_eq_some_iff] at hi ⊢
      rcases hi with h | h
      · exact h
      · exact ⟨-1, by simpa using h⟩
    by_cases hg : env "g" = 0
    · refine ⟨rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingAtStationaryLinearWeight, stationaryTests, g, v, z, hg]
    · refine ⟨rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor, by simp, ?_, ht.2⟩
      simp only [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingWithSlopeNormalizedFactor, movingTests, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, false_implies, implies_true, and_true]
      exact ⟨hr, by read_complex [g, v, z, hg], hp⟩

end OSR.Rubi
