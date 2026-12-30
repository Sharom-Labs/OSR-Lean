module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.SecondAffineQuadraticCancellation
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The written range at the second affine root

A regular source point can have a vanishing second resultant, with
both orders nonintegral. The
literal result is then undefined independently of the residual
primitive values. Polynomial cancellation and constant extraction
cover those parameters without changing the source.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.SecondAffineQuadraticCancellation

private noncomputable def sample {K : Type} [Field K] (s : String) : K :=
  if s = "a" ∨ s = "e" ∨ s = "f" then 0 else if s = "m" then 1/2 else if s = "n" then -3/2 else 1

private theorem half_ne_int {K : Type} [NontriviallyNormedField K] [CharZero K] {u : K}
    (k : ℤ) (hk : ¬ (2 : ℤ) ∣ k) (hu : u * ((2 : ℤ) : K) = k) (j : ℤ) : u ≠ j :=
  fun h => InterpretationLaws.not_exists_int_and_of_not_dvd (quadraticBase := fun _ => True) k 2 hk hu ⟨j, h, trivial⟩

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, PowerExtension.complexWithHeads,
    Complex.cpow_natCast, Complex.cpow_neg_one, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    assignmentWithIntegralValues, List.lookup, List.head!])

local macro "read_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff])

private theorem real_sources : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ 0 < t+t^2 ∧ 0 < t^2 := by
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t h
  exact ⟨h, by positivity, by positivity⟩

private theorem complex_sources : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane ∧
    t+t^2 ∈ Complex.slitPlane ∧ t^2 ∈ Complex.slitPlane := by
  have h₁ : ContinuousAt (fun t : ℂ => t+t^2) 1 := by fun_prop
  have h₂ : ContinuousAt (fun t : ℂ => t^2) 1 := by fun_prop
  have ht : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num))
  exact ht.and
    ((h₁.eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))).and
      (h₂.eventually (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))))

/-- Restore the written selectors without changing the literal conclusion. -/
def rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted : CalculusRule :=
  { rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion with
    id := rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:99"
    conditions := [.nint (v "m"), .nint n, .gt (v "m") (z 0), .gt (z (-1)) n] }

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor : CalculusRule :=
  { rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion with
    id := rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion.id ++ "AtSharedSecondFactor"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:99"
    conditions := movingTests true
    result := movingResult
    integrals := [("I1", movingResidual true)] }

theorem rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor_holds_real :
    rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor.HoldsForAllExponents .real :=
  moving InterpretationLaws.real true

theorem rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor_holds_complex :
    rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (moving InterpretationLaws.complex true)

/-- Replace the result while keeping the original input and parameter order. -/
def rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor : CalculusRule :=
  { rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion with
    id := rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion.id ++ "AtStationarySecondFactor"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:99"
    conditions := stationaryTests
    result := stationaryResult
    integrals := [("I1", stationaryResidual true)] }

theorem rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor_holds_real :
    rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor.HoldsForAllExponents .real :=
  stationary InterpretationLaws.real true

theorem rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor_holds_complex :
    rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary InterpretationLaws.complex true)

/-- The printed inverse of the second resultant is undefined at an interior source point. -/
theorem rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted_not_holds_real : ¬ rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted) rfl ?_ (sample : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    simp only [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) <;> rfl
  · read_real [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, v, z, a, b, c, f, g, n, add, mul, sqE, neg,
      half_ne_int (u := (1/2 : ℝ)) 1 (by decide) (by norm_num),
        half_ne_int (u := (-(3/2) : ℝ)) (-3) (by decide) (by norm_num)]
  · filter_upwards [real_sources] with t ⟨ht, hq, hq'⟩
    read_real [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, ht, hq, hq', ht.ne', hq.ne', hq'.ne']
  · intro Φ
    read_real [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, assignmentWithIntegralValues]

/-- On the written domain select the literal formula, polynomial cancellation, or extraction. -/
theorem rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted [] [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_real [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, v, z, a, b, c, f, g, n, add, mul, sqE, neg,
      half_ne_int (u := (1/2 : ℝ)) 1 (by decide) (by norm_num),
        half_ne_int (u := (-(3/2) : ℝ)) (-3) (by decide) (by norm_num)]
  · filter_upwards [real_sources] with t ⟨ht, hq, hq'⟩
    read_real [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, ht, hq, hq', ht.ne', hq.ne', hq'.ne']
  · intro E _ env t ht
    by_cases hr : env "c" * env "f"^2 + -1 * (env "b" * env "f" * env "g") + env "a" * env "g"^2 = 0
    · by_cases hg : env "g" = 0
      · refine ⟨rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor, by simp, ?_, ht.2⟩
        read_real [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor, stationaryTests, g, v, z, hg]
      · refine ⟨rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor, by simp, ?_, ht.2⟩
        read_real [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor, movingTests, resultant, v, z, a, b, c, f, g, n, add, mul, sqE, neg, hg]
        simpa [mul_assoc] using hr
    · refine ⟨rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, by simp, ?_, ht.2⟩
      read_real [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion]
      simpa [mul_assoc, add_assoc, add_left_comm, add_comm] using hr

/-- The printed inverse of the second resultant is undefined at an interior source point. -/
theorem rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted_not_holds_complex : ¬ rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted) rfl ?_ (sample : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    simp only [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) <;> rfl
  · read_complex [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, v, z, a, b, c, f, g, n, add, mul, sqE, neg,
      half_ne_int (u := (1/2 : ℂ)) 1 (by decide) (by norm_num),
        half_ne_int (u := (-(3/2) : ℂ)) (-3) (by decide) (by norm_num)]
  · filter_upwards [complex_sources] with t ⟨ht, hq, hq'⟩
    read_complex [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, ht, hq, hq', Complex.slitPlane_ne_zero ht, Complex.slitPlane_ne_zero hq, Complex.slitPlane_ne_zero hq']
  · intro Φ
    read_complex [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, assignmentWithIntegralValues]

/-- On the written domain select the literal formula, polynomial cancellation, or extraction. -/
theorem rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted [] [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, v, z, a, b, c, f, g, n, add, mul, sqE, neg,
      half_ne_int (u := (1/2 : ℂ)) 1 (by decide) (by norm_num),
        half_ne_int (u := (-(3/2) : ℂ)) (-3) (by decide) (by norm_num)]
  · filter_upwards [complex_sources] with t ⟨ht, hq, hq'⟩
    read_complex [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAsPrinted, rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, sample, ht, hq, hq', Complex.slitPlane_ne_zero ht, Complex.slitPlane_ne_zero hq, Complex.slitPlane_ne_zero hq']
  · intro E _ env t ht
    by_cases hr : env "c" * env "f"^2 + -1 * (env "b" * env "f" * env "g") + env "a" * env "g"^2 = 0
    · by_cases hg : env "g" = 0
      · refine ⟨rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor, by simp, ?_, ht.2⟩
        read_complex [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtStationarySecondFactor, stationaryTests, g, v, z, hg]
      · refine ⟨rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor, by simp, ?_, ht.2⟩
        read_complex [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansionAtSharedSecondFactor, movingTests, resultant, v, z, a, b, c, f, g, n, add, mul, sqE, neg, hg]
        simpa [mul_assoc] using hr
    · refine ⟨rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_01_03Rule023TwoLinearPowersOverQuadraticExpansion]
      simpa [mul_assoc, add_assoc, add_left_comm, add_comm] using hr

end OSR.Rubi
