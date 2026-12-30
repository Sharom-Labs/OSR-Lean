module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsForLegacySharedQuarticDivisors
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsQuarticRationalExpansionsWithWrittenDivisorsByFour
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The written range for a quartic over a shared quadratic divisor

At `x=2` with `m=4`, `x⁴-1` and `1+x²` are both regular, but the coefficient
resultant is zero. This is a failure of the literal reduction, not a
singularity of the input. A polynomial quotient repairs that branch;
stationary and nonzero-resultant variants cover the other cases.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.SharedQuarticDenominator

private def sample {K : Type} [Ring K] (s : String) : K :=
  if s = "a" then -1 else if s = "b" then 0 else if s = "p" then -2 else if s = "m" then 4 else 1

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

/-- A zero resultant makes the original printed coefficient undefined. -/
theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten_not_holds_real :
    ¬ rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℝ) 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [real_pow_four, r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_real] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    real_defined [real_pow_four, r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, hX, hQ, hD, hX.ne', hQ.ne', Real.rpow_natCast]
  · intro Φ
    real_defined [real_pow_four, r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, List.head!]

/-- The three cases between them contain the entire written source domain. -/
theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten [] [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_real] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, hX, hQ, hD, hX.ne', hQ.ne', Real.rpow_natCast]
  · intro E _ env t ht
    have K := PowerDerivativeLaws.realWithHeads E
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, QuadraticDenominatorDegeneracies.guards, QuadraticDenominatorDegeneracies.e, he]
    by_cases hR : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (resultant true) = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, tests, resultant, add, SharedQuarticDenominator.sq, mul, v, z, a, b, c, QuadraticDenominatorDegeneracies.d, QuadraticDenominatorDegeneracies.e, K.pow_two, he] at hR ⊢ <;> assumption
    · refine ⟨rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, resultant, add, SharedQuarticDenominator.sq, mul, v, z, a, b, c, QuadraticDenominatorDegeneracies.d, QuadraticDenominatorDegeneracies.e, K.pow_two] at hR ⊢ <;> assumption

/-- A zero resultant makes the original printed coefficient undefined. -/
theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten_not_holds_complex :
    ¬ rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℂ) 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors] at hi
    rcases hi with rfl | rfl <;> rfl
  · read_complex [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    read_complex [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, hX, hQ, hD, Complex.slitPlane_ne_zero hX, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    read_complex [r, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, List.head!]

/-- The three cases between them contain the entire written source domain. -/
theorem rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten [] [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    read_complex [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsWritten, rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, hX, hQ, hD, Complex.slitPlane_ne_zero hX, Complex.slitPlane_ne_zero hQ]
  · intro E _ env t ht
    have K := PowerDerivativeLaws.complexWithHeads E
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, QuadraticDenominatorDegeneracies.guards, QuadraticDenominatorDegeneracies.e, he]
    by_cases hR : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (resultant true) = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, tests, resultant, add, SharedQuarticDenominator.sq, mul, v, z, a, b, c, QuadraticDenominatorDegeneracies.d, QuadraticDenominatorDegeneracies.e, K.pow_two, he] at hR ⊢ <;> assumption
    · refine ⟨rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Version4_16Rule059XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, resultant, add, SharedQuarticDenominator.sq, mul, v, z, a, b, c, QuadraticDenominatorDegeneracies.d, QuadraticDenominatorDegeneracies.e, K.pow_two] at hR ⊢ <;> assumption

/-- A zero resultant makes the original printed coefficient undefined. -/
theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℝ) 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [real_pow_four, r, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_real] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    real_defined [real_pow_four, r, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, hX, hQ, hD, hX.ne', hQ.ne', Real.rpow_natCast]
  · intro Φ
    real_defined [real_pow_four, r, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, List.head!]

/-- The three cases between them contain the entire written source domain. -/
theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor] .real := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℝ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_real] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, hX, hQ, hD, hX.ne', hQ.ne', Real.rpow_natCast]
  · intro E _ env t ht
    have K := PowerDerivativeLaws.realWithHeads E
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, QuadraticDenominatorDegeneracies.guards, QuadraticDenominatorDegeneracies.e, he]
    by_cases hR : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (resultant false) = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, tests, resultant, add, SharedQuarticDenominator.sq, mul, v, z, a, b, c, QuadraticDenominatorDegeneracies.d, QuadraticDenominatorDegeneracies.e, K.pow_two, he] at hR ⊢ <;> assumption
    · refine ⟨rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, by simp, ?_, ht.2⟩
      real_defined [real_pow_four, CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, resultant, add, SharedQuarticDenominator.sq, mul, v, z, a, b, c, QuadraticDenominatorDegeneracies.d, QuadraticDenominatorDegeneracies.e, K.pow_two] at hR ⊢ <;> assumption

/-- A zero resultant makes the original printed coefficient undefined. -/
theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample : String → ℂ) 2 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors] at hi
    rcases hi with rfl | rfl <;> rfl
  · read_complex [r, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    read_complex [r, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, hX, hQ, hD, Complex.slitPlane_ne_zero hX, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    read_complex [r, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, List.head!]

/-- The three cases between them contain the entire written source domain. -/
theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted [] [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (sample : String → ℂ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff]
  · filter_upwards [around_complex] with u hu
    obtain ⟨hX, hQ, hD⟩ := hu
    read_complex [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted, rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, quarticSourceWithSelectors, sample, z, add, mul, v, p, SharedQuarticDenominator.sq, a, b, c, intValue?_eq_some_iff, hX, hQ, hD, Complex.slitPlane_ne_zero hX, Complex.slitPlane_ne_zero hQ]
  · intro E _ env t ht
    have K := PowerDerivativeLaws.complexWithHeads E
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtConstantQuadraticDivisor, QuadraticDenominatorDegeneracies.guards, QuadraticDenominatorDegeneracies.e, he]
    by_cases hR : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (resultant false) = 0
    · refine ⟨rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAtSharedQuadraticFactor, tests, resultant, add, SharedQuarticDenominator.sq, mul, v, z, a, b, c, QuadraticDenominatorDegeneracies.d, QuadraticDenominatorDegeneracies.e, K.pow_two, he] at hR ⊢ <;> assumption
    · refine ⟨rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, by simp, ?_, ht.2⟩
      read_complex [rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, resultant, add, SharedQuarticDenominator.sq, mul, v, z, a, b, c, QuadraticDenominatorDegeneracies.d, QuadraticDenominatorDegeneracies.e, K.pow_two] at hR ⊢ <;> assumption

end OSR.Rubi
