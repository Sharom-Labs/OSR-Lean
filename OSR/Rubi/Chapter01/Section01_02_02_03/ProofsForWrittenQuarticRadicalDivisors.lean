module

public import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsForCenteredQuarticRadicalOrders
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written quartic square-root recurrences at a common root

Use `q=-2`, `a=d=-1`, `b=0`, and `c=e=1`. Both the quadratic
and the quartic are positive at `2`, and the written discriminant
is nonzero when present. The printed result still divides by the
zero resultant. The other possible zero in its denominator, `d=0`,
is tested separately when routing the replacement cases.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.QuarticRadicalSharedFactor

private def sample {K : Type} [Ring K] (s : String) : K :=
  if s = "a" ∨ s = "d" then -1 else if s = "q" then -2 else if s = "b" then 0 else 1

private theorem real_near : ∀ᶠ t : ℝ in 𝓝 2, 0 < -1+t^2 ∧ 0 < -1+t^4 := by
  have h₂ : ContinuousAt (fun t : ℝ => -1+t^2) 2 := by fun_prop
  have h₄ : ContinuousAt (fun t : ℝ => -1+t^4) 2 := by fun_prop
  exact (h₂.eventually (lt_mem_nhds (by norm_num))).and (h₄.eventually (lt_mem_nhds (by norm_num)))

private theorem complex_near : ∀ᶠ t : ℂ in 𝓝 2, (-1+t^2) ∈ Complex.slitPlane ∧ (-1+t^4) ∈ Complex.slitPlane := by
  have h₂ : ContinuousAt (fun t : ℂ => -1+t^2) 2 := by fun_prop
  have h₄ : ContinuousAt (fun t : ℂ => -1+t^4) 2 := by fun_prop
  exact (h₂.eventually (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))).and
    (h₄.eventually (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num))))

private theorem sample_sqrt_ne_zero {t : ℂ} (hq : -1 + t^4 ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt (-1 + t^4) ≠ 0 := by
  intro hz
  have hs := InterpretationLaws.complex.root_sq (-1 + t^4)
    (⟨(intValue?_eq_some_iff _ _).2 (by norm_num), Or.inl hq⟩)
  change ComplexFunctions.sqrt (-1 + t^4) ^ 2 = -1 + t^4 at hs
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at hs
  exact Complex.slitPlane_ne_zero hq hs.symm

local macro "read_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| real_defined [$ts,*, CoverageReading.real, PowerExtension.realWithHeads,
    FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, q, a, b, c, d, e, z, v, add, mul, squareExpr, neg] $loc)

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, q, a, b, c, d, e, z, v, add, mul, squareExpr, neg,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, PowerExtension.complexWithHeads,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, List.lookup, List.head!] $loc)

/-- At the written witness the result has no value, independently of residual values. -/
theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted_not_holds_real : ¬ rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted) rfl ?_ (sample : String → ℝ) 2 ?_ ?_ ?_
  · intro j hj
    simp only [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    rfl
  · read_real [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample] at ⊢
  · filter_upwards [real_near] with t ⟨hu, hq⟩
    read_real [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample, PowerExtension.real, FieldInterpretation.real, Real.rpow_natCast, hu, hq, hu.ne', hq.ne'] at ⊢
    have hle : 1 ≤ t^4 := by linarith only [hq]
    simp [hle, (Real.sqrt_pos.2 hq).ne']
  · intro Φ
    read_real [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample, assignmentWithIntegralValues] at ⊢

/-- The established and replacement charts retain the written source. -/
theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted [] [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept,
      rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_real [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample] at ⊢
  · filter_upwards [real_near] with t ⟨hu, hq⟩
    read_real [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample, PowerExtension.real, FieldInterpretation.real, Real.rpow_natCast, hu, hq, hu.ne', hq.ne'] at ⊢
    have hle : 1 ≤ t^4 := by linarith only [hq]
    simp [hle, (Real.sqrt_pos.2 hq).ne']
  · intro E _ env t ht
    have hq := ht.1 (.gt (z (-1)) q) (by simp [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted])
    have hn : env "q"+1 ≠ 0 := by
      intro h
      have he : env "q" = -1 := by linear_combination h
      read_real [he] at hq
    have ho : 1+2*env "q" ≠ 0 := by
      intro h
      have he : env "q" = -1/2 := by linear_combination (1/2 : ℝ) * h
      read_real [he, Real.zero_rpow] at hq
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor, by simp, ?_, ht.2⟩
      read_real [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor, stationaryTests, he] at ⊢
    by_cases hr : env "c"*env "d"^2 + -(env "b"*(env "d"*env "e")) + env "a"*env "e"^2 = 0
    · refine ⟨rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      read_real [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor, sharedTests, resultantExpr, he, hr, mul_assoc] at ⊢
    by_cases hd : env "d" = 0
    · have ha : env "a" ≠ 0 := fun ha => hr (by simp [ha, hd])
      refine ⟨rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept, by simp, ?_, ht.2⟩
      read_real [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept, centerTests, order, hd, he, ha, ho] at ⊢
    · refine ⟨rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, by simp, ?_, ht.2⟩
      read_real [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, hd, hn, mul_assoc] at ⊢
      intro h
      apply hr
      linear_combination h

/-- At the written witness the result has no value, independently of residual values. -/
theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted_not_holds_complex : ¬ rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted) rfl ?_ (sample : String → ℂ) 2 ?_ ?_ ?_
  · intro j hj
    simp only [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    rfl
  · read_complex [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample] at ⊢
  · filter_upwards [complex_near] with t ⟨hu, hq⟩
    read_complex [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample, hu, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq] at ⊢
    exact Or.inl (sample_sqrt_ne_zero hq)
  · intro Φ
    read_complex [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample, assignmentWithIntegralValues] at ⊢

/-- The established and replacement charts retain the written source. -/
theorem rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted [] [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept,
      rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample] at ⊢
  · filter_upwards [complex_near] with t ⟨hu, hq⟩
    read_complex [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, sample, hu, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq] at ⊢
    exact Or.inl (sample_sqrt_ne_zero hq)
  · intro E _ env t ht
    have hq := ht.1 (.gt (z (-1)) q) (by simp [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAsPrinted])
    have hn : env "q"+1 ≠ 0 := by
      intro h
      have he : env "q" = -1 := by linear_combination h
      read_complex [he] at hq
    have ho : 1+2*env "q" ≠ 0 := by
      intro h
      have he : env "q" = -1/2 := by linear_combination (1/2 : ℂ) * h
      read_complex [he, Complex.div_re, Complex.div_im, Complex.normSq_apply] at hq
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtStationaryQuadraticFactor, stationaryTests, he] at ⊢
    by_cases hr : env "c"*env "d"^2 + -(env "b"*(env "d"*env "e")) + env "a"*env "e"^2 = 0
    · refine ⟨rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtSharedQuadraticFactor, sharedTests, resultantExpr, he, hr, mul_assoc] at ⊢
    by_cases hd : env "d" = 0
    · have ha : env "a" ≠ 0 := fun ha => hr (by simp [ha, hd])
      refine ⟨rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReductionAtZeroIntercept, centerTests, order, hd, he, ha, ho] at ⊢
    · refine ⟨rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_03Version4_16Rule039QuadraticBinomialPowerOverSqrtQuarticTrinomialReduction, hd, hn, mul_assoc] at ⊢
      intro h
      apply hr
      linear_combination h

/-- At the written witness the result has no value, independently of residual values. -/
theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted_not_holds_real : ¬ rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted) rfl ?_ (sample : String → ℝ) 2 ?_ ?_ ?_
  · intro j hj
    simp only [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    rfl
  · read_real [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample] at ⊢
  · filter_upwards [real_near] with t ⟨hu, hq⟩
    read_real [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample, PowerExtension.real, FieldInterpretation.real, Real.rpow_natCast, hu, hq, hu.ne', hq.ne'] at ⊢
    have hle : 1 ≤ t^4 := by linarith only [hq]
    simp [hle, (Real.sqrt_pos.2 hq).ne']
  · intro Φ
    read_real [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample, assignmentWithIntegralValues] at ⊢

/-- The established and replacement charts retain the written source. -/
theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted [] [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept,
      rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_real [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample] at ⊢
  · filter_upwards [real_near] with t ⟨hu, hq⟩
    read_real [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample, PowerExtension.real, FieldInterpretation.real, Real.rpow_natCast, hu, hq, hu.ne', hq.ne'] at ⊢
    have hle : 1 ≤ t^4 := by linarith only [hq]
    simp [hle, (Real.sqrt_pos.2 hq).ne']
  · intro E _ env t ht
    have hq := ht.1 (.gt (z (-1)) q) (by simp [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted])
    have hn : env "q"+1 ≠ 0 := by
      intro h
      have he : env "q" = -1 := by linear_combination h
      read_real [he] at hq
    have ho : 1+2*env "q" ≠ 0 := by
      intro h
      have he : env "q" = -1/2 := by linear_combination (1/2 : ℝ) * h
      read_real [he, Real.zero_rpow] at hq
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor, by simp, ?_, ht.2⟩
      read_real [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor, stationaryTests, he] at ⊢
    by_cases hr : env "c"*env "d"^2 + env "a"*env "e"^2 = 0
    · refine ⟨rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      read_real [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor, sharedTests, resultantExpr, he, hr, mul_assoc] at ⊢
    by_cases hd : env "d" = 0
    · have ha : env "a" ≠ 0 := fun ha => hr (by simp [ha, hd])
      refine ⟨rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept, by simp, ?_, ht.2⟩
      read_real [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept, centerTests, order, hd, he, ha, ho] at ⊢
    · refine ⟨rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, by simp, ?_, ht.2⟩
      read_real [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, hd, hn, hr, add_assoc, add_left_comm, add_comm, mul_assoc] at ⊢

/-- At the written witness the result has no value, independently of residual values. -/
theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted_not_holds_complex : ¬ rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted) rfl ?_ (sample : String → ℂ) 2 ?_ ?_ ?_
  · intro j hj
    simp only [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    rfl
  · read_complex [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample] at ⊢
  · filter_upwards [complex_near] with t ⟨hu, hq⟩
    read_complex [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample, hu, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq] at ⊢
    exact Or.inl (sample_sqrt_ne_zero hq)
  · intro Φ
    read_complex [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample, assignmentWithIntegralValues] at ⊢

/-- The established and replacement charts retain the written source. -/
theorem rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted [] [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept,
      rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample] at ⊢
  · filter_upwards [complex_near] with t ⟨hu, hq⟩
    read_complex [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted, rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, sample, hu, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq] at ⊢
    exact Or.inl (sample_sqrt_ne_zero hq)
  · intro E _ env t ht
    have hq := ht.1 (.gt (z (-1)) q) (by simp [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAsPrinted])
    have hn : env "q"+1 ≠ 0 := by
      intro h
      have he : env "q" = -1 := by linear_combination h
      read_complex [he] at hq
    have ho : 1+2*env "q" ≠ 0 := by
      intro h
      have he : env "q" = -1/2 := by linear_combination (1/2 : ℂ) * h
      read_complex [he, Complex.div_re, Complex.div_im, Complex.normSq_apply] at hq
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtStationaryQuadraticFactor, stationaryTests, he] at ⊢
    by_cases hr : env "c"*env "d"^2 + env "a"*env "e"^2 = 0
    · refine ⟨rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtSharedQuadraticFactor, sharedTests, resultantExpr, he, hr, mul_assoc] at ⊢
    by_cases hd : env "d" = 0
    · have ha : env "a" ≠ 0 := fun ha => hr (by simp [ha, hd])
      refine ⟨rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReductionAtZeroIntercept, centerTests, order, hd, he, ha, ho] at ⊢
    · refine ⟨rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_03Version4_16Rule040QuadraticBinomialPowerOverSqrtQuarticBinomialReduction, hd, hn, hr, add_assoc, add_left_comm, add_comm, mul_assoc] at ⊢

end OSR.Rubi
