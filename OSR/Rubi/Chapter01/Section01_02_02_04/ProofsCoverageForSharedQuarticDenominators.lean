module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsForSharedQuarticDenominators
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsQuarticRationalExpansionsWithWrittenDivisorsByTwo
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The written range for a quartic over a shared quadratic divisor

At `x=2`, `x⁴-1` and `1+x²` are both regular, but the coefficient
resultant is zero. This is a failure of the literal reduction, not a
singularity of the input. A polynomial quotient repairs that branch;
stationary and nonzero-resultant variants cover the other cases.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.SharedQuarticDenominator

private def sample {K : Type} [Ring K] (s : String) : K :=
  if s = "a" then -1 else if s = "b" then 0 else if s = "p" then -2 else 1

private theorem around_real : ∀ᶠ t : ℝ in 𝓝 2, (0 < t) ∧ (0 < -1 + t^4) ∧ (1+t^2 ≠ 0) := by
  have h : ContinuousAt (fun t : ℝ => -1 + t^4) 2 := by fun_prop
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 2 by norm_num), h.eventually (lt_mem_nhds (show (0 : ℝ) < -1 + (2 : ℝ)^4 by norm_num))]
    with t ht hq
  exact ⟨ht, hq, (by positivity : 0 < (1 : ℝ) + t^2).ne'⟩

private theorem around_complex : ∀ᶠ t : ℂ in 𝓝 2,
    t ∈ Complex.slitPlane ∧ -1 + t^4 ∈ Complex.slitPlane ∧ 1+t^2 ≠ 0 := by
  have h : ContinuousAt (fun t : ℂ => -1 + t^4) 2 := by fun_prop
  have h' : ContinuousAt (fun t : ℂ => 1 + t^2) 2 := by fun_prop
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show (2 : ℂ) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]),
    h.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
    h'.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with t ht hq hd
  exact ⟨ht, hq, Complex.slitPlane_ne_zero hd⟩

private theorem real_pow_four (u : ℝ) : PowerExtension.real.pow u 4 = u^4 := Real.rpow_natCast u 4

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    PowerExtension.complexWithHeads, Complex.cpow_natCast, Complex.cpow_neg_one,
    assignmentWithIntegralValues, List.lookup, List.head!, $ts,*] $[$loc]?)

/-- The printed result is undefined at a regular source point. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℝ) 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [real_pow_four, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, intValue?_eq_some_iff]
  · filter_upwards [around_real] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    real_defined [real_pow_four, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, hX, hQ, hD, hX.ne', hQ.ne', Real.rpow_natCast, intValue?_eq_some_iff]
  · intro Φ
    real_defined [real_pow_four, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, intValue?_eq_some_iff, List.head!]

/-- Every written chart point belongs to one of the three proved cases. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_real] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, hX, hQ, hD, hX.ne', hQ.ne', Real.rpow_natCast, intValue?_eq_some_iff]
  · intro E _ env t ht
    have K := PowerDerivativeLaws.realWithHeads E
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, QuadraticDenominatorDegeneracies.guards, QuadraticDenominatorDegeneracies.e, he]
    by_cases hRes : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env (resultant true) = 0
    · refine ⟨rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, tests, resultant, add, mul, SharedQuarticDenominator.sq, a, b, c, z, v, QuadraticDenominatorDegeneracies.d,
        QuadraticDenominatorDegeneracies.e, K.pow_two, he, hRes] at * <;> first | exact hRes | tauto
    · refine ⟨rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant, by simp, ?_, ht.2⟩
      have hDisc := ht.1 (.ne (add (SharedQuarticDenominator.sq b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0)) (by simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, quarticSourceWithSelectors])
      have hp := ht.1 (.gt (z (-1)) p) (by simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, quarticSourceWithSelectors])
      have hm := ht.1 (.gt (v "m") (z 0)) (by simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, quarticSourceWithSelectors])
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionCopy, resultant, add, mul, SharedQuarticDenominator.sq, a, b, c, z, v, QuadraticDenominatorDegeneracies.d,
        QuadraticDenominatorDegeneracies.e, K.pow_two, mul_assoc, hRes] at *
      first | assumption | tauto

/-- The printed result is undefined at a regular source point. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℂ) 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors] at hi
    rcases hi with rfl | rfl <;> rfl
  · read_complex [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    read_complex [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, hX, hQ, hD, Complex.slitPlane_ne_zero hX, Complex.slitPlane_ne_zero hQ, intValue?_eq_some_iff]
  · intro Φ
    read_complex [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, intValue?_eq_some_iff, List.head!]

/-- Every written chart point belongs to one of the three proved cases. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    read_complex [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, hX, hQ, hD, Complex.slitPlane_ne_zero hX, Complex.slitPlane_ne_zero hQ, intValue?_eq_some_iff]
  · intro E _ env t ht
    have K := PowerDerivativeLaws.complexWithHeads E
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, QuadraticDenominatorDegeneracies.guards, QuadraticDenominatorDegeneracies.e, he]
    by_cases hRes : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env (resultant true) = 0
    · refine ⟨rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, tests, resultant, add, mul, SharedQuarticDenominator.sq, a, b, c, z, v, QuadraticDenominatorDegeneracies.d,
        QuadraticDenominatorDegeneracies.e, K.pow_two, he, hRes] at * <;> first | exact hRes | tauto
    · refine ⟨rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant, by simp, ?_, ht.2⟩
      have hDisc := ht.1 (.ne (add (SharedQuarticDenominator.sq b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0)) (by simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, quarticSourceWithSelectors])
      have hp := ht.1 (.gt (z (-1)) p) (by simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, quarticSourceWithSelectors])
      have hm := ht.1 (.gt (v "m") (z 0)) (by simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted, quarticSourceWithSelectors])
      read_complex [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenTestsAndResultant, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionCopy, resultant, add, mul, SharedQuarticDenominator.sq, a, b, c, z, v, QuadraticDenominatorDegeneracies.d,
        QuadraticDenominatorDegeneracies.e, K.pow_two, mul_assoc, hRes] at *
      first | assumption | tauto

/-- The printed result is undefined at a regular source point. -/
theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℝ) 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [real_pow_four, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, intValue?_eq_some_iff]
  · filter_upwards [around_real] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    real_defined [real_pow_four, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, hX, hQ, hD, hX.ne', hQ.ne', Real.rpow_natCast, intValue?_eq_some_iff]
  · intro Φ
    real_defined [real_pow_four, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, intValue?_eq_some_iff, List.head!]

/-- Every written chart point belongs to one of the three proved cases. -/
theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_real] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, hX, hQ, hD, hX.ne', hQ.ne', Real.rpow_natCast, intValue?_eq_some_iff]
  · intro E _ env t ht
    have K := PowerDerivativeLaws.realWithHeads E
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, QuadraticDenominatorDegeneracies.guards, QuadraticDenominatorDegeneracies.e, he]
    by_cases hRes : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env (resultant false) = 0
    · refine ⟨rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, tests, resultant, add, mul, SharedQuarticDenominator.sq, a, b, c, z, v, QuadraticDenominatorDegeneracies.d,
        QuadraticDenominatorDegeneracies.e, K.pow_two, he, hRes] at * <;> first | exact hRes | tauto
    · refine ⟨rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, resultant, add, mul, SharedQuarticDenominator.sq, a, b, c, z, v, QuadraticDenominatorDegeneracies.d,
        QuadraticDenominatorDegeneracies.e, K.pow_two, mul_assoc, hRes] at * <;> first | exact hRes | tauto

/-- The printed result is undefined at a regular source point. -/
theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℂ) 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors] at hi
    rcases hi with rfl | rfl <;> rfl
  · read_complex [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    read_complex [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, hX, hQ, hD, Complex.slitPlane_ne_zero hX, Complex.slitPlane_ne_zero hQ, intValue?_eq_some_iff]
  · intro Φ
    read_complex [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, r, intValue?_eq_some_iff, List.head!]

/-- Every written chart point belongs to one of the three proved cases. -/
theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    read_complex [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, hX, hQ, hD, Complex.slitPlane_ne_zero hX, Complex.slitPlane_ne_zero hQ, intValue?_eq_some_iff]
  · intro E _ env t ht
    have K := PowerDerivativeLaws.complexWithHeads E
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, QuadraticDenominatorDegeneracies.guards, QuadraticDenominatorDegeneracies.e, he]
    by_cases hRes : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env (resultant false) = 0
    · refine ⟨rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, tests, resultant, add, mul, SharedQuarticDenominator.sq, a, b, c, z, v, QuadraticDenominatorDegeneracies.d,
        QuadraticDenominatorDegeneracies.e, K.pow_two, he, hRes] at * <;> first | exact hRes | tauto
    · refine ⟨rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, resultant, add, mul, SharedQuarticDenominator.sq, a, b, c, z, v, QuadraticDenominatorDegeneracies.d,
        QuadraticDenominatorDegeneracies.e, K.pow_two, mul_assoc, hRes] at * <;> first | exact hRes | tauto

end OSR.Rubi
