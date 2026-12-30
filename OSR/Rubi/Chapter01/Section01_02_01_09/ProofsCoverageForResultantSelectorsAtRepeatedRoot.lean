module

public import OSR.Rubi.Chapter01.Section01_02_01_09.ProofsForWeightedRepeatedQuadratic
public import OSR.Toolkit.VariantCoverage
import Mathlib.Data.String.Basic
import Std.Data.DHashMap.Internal.AssocList.Lemmas

@[expose] public section

/-! # Written coverage for polynomial-weighted reductions at repeated roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Heads Filter Topology
open WeightedRepeatedQuadratic (discrTest degreeTest polyTest orderTest degreeNonzero px)
open OSR.Toolkit.CenteredPowerPrimitive (z)

private abbrev delta := OSR.Toolkit.AffineQuadraticResonance.discriminant

local macro "coverage_read" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update,
    DefinedSomewhere, DefinedSomewhereWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    delta, OSR.Toolkit.AffineQuadraticResonance.discriminant] $loc)

private theorem half_ne_int {𝕜 : Type} [RCLike 𝕜] (n : ℤ) : (1/2 : 𝕜) ≠ n := by
  intro h
  have hz : (1 : 𝕜) = ((n*2 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * h
  have hz' : (1 : ℤ) = n*2 := by exact_mod_cast hz
  omega

private theorem poly_sample {𝕜 : Type} [RCLike 𝕜] :
    Heads.IsPolynomialFunction (⟨fun x => x ^ 2, fun _ => True⟩ : PartialFunction 𝕜) := by
  exact ⟨Polynomial.X ^ 2, fun _ => ⟨trivial, by simp⟩⟩

private theorem poly_sample_value {𝕜 : Type} [RCLike 𝕜] :
    Heads.polynomialOfFunction (fun x : 𝕜 => x ^ 2) = Polynomial.X ^ 2 :=
  Heads.polynomialOfFunction_eq (fun _ => by simp)

private def coverageSample {𝕜 : Type} [RCLike 𝕜] (s : String) : 𝕜 :=
  if s = "b" ∨ s = "d" then 2 else if s = "p" then -2 else if s = "q" then 1/2 else 1

theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads (by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient, Heads.polynomialQuotient, Heads.polynomialRemainder])
    let W : HeadInterpretation ℝ := { E with fn := fun _ xs => xs.head! ^ 2, fnDefined := fun _ _ => True }
    have hW : W.Admits HeadSemantics.real rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads := hE
    have hp := (hW Heads.isPolynomial (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
    have hx := (hW Heads.polynomialDegree (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
    have hpoly := (hp [⟨fun x => x ^ 2, fun _ => True⟩] []).2 (poly_sample (𝕜 := ℝ))
    have hdegree : W.bind Heads.polynomialDegree.sym [fun x => x ^ 2] [] = 2 := (hx.1 [fun x => x ^ 2] []).trans (by simp [poly_sample_value])
    have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
    have hcc : W.bind Heads.polynomialCoefficient.sym [fun x => x ^ 2] [2] = 1 := by
      exact (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).2.trans (by simp [poly_sample_value])
    have hcd : W.bindDefined Heads.polynomialCoefficient.sym [⟨fun x => x ^ 2, fun _ => True⟩] [2] :=
      (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).1
    have hdd := (hx.2 [⟨fun x => x ^ 2, fun _ => True⟩] []).2 ⟨poly_sample, by simp [poly_sample_value]⟩
    simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdegree hdd hcc hcd
    refine ⟨W, coverageSample, 0, hW, ?_, ?_⟩
    · intro c hc
      simp only [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        coverage_read [coverageSample, W, List.head!, hpoly, hdegree, hdd, hcc, hcd, half_ne_int] at ⊢
    · have h1 : ContinuousAt (fun x : ℝ => 1 + 2*x + x^2) 0 := by fun_prop
      have h2 : ContinuousAt (fun x : ℝ => 2 + x + x^2) 0 := by fun_prop
      filter_upwards [h1.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num)), h2.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with u hu hv
      coverage_read [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, coverageSample, W, List.head!, hu, hv] at ⊢
  · intro EI _ env t ht
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ env t ht
    · intro env t hs hdelta
      refine ⟨?_, hs.2⟩
      intro c hc
      change c ∈ discrTest :: rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.conditions at hc
      rcases List.mem_cons.1 hc with rfl | h
      · coverage_read [discrTest, hdelta] at ⊢
      · exact hs.1 c h
    · intro env t hs hdelta
      have hdeg := hs.1 degreeTest (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeTest, px])
      have hord := hs.1 orderTest (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, orderTest])
      have hPoly := hs.1 polyTest (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, polyTest, px])
      have hc := hs.1 degreeNonzero (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeNonzero])
      refine ⟨?_, hs.2⟩
      intro c h
      simp only [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact hPoly
      · coverage_read [degreeTest] at hdeg ⊢
        simp_all
      · coverage_read [hdelta] at ⊢
      · exact hs.1 _ (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted])
      · coverage_read [orderTest] at hord ⊢
        linarith

theorem rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads (by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient, Heads.polynomialQuotient, Heads.polynomialRemainder])
    let W : HeadInterpretation ℂ := { E with fn := fun _ xs => xs.head! ^ 2, fnDefined := fun _ _ => True }
    have hW : W.Admits HeadSemantics.complex rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads := hE
    have hp := (hW Heads.isPolynomial (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
    have hx := (hW Heads.polynomialDegree (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
    have hpoly := (hp [⟨fun x => x ^ 2, fun _ => True⟩] []).2 (poly_sample (𝕜 := ℂ))
    have hdegree : W.bind Heads.polynomialDegree.sym [fun x => x ^ 2] [] = 2 := (hx.1 [fun x => x ^ 2] []).trans (by simp [poly_sample_value])
    have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.heads, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction.heads]) _ rfl)
    have hcc : W.bind Heads.polynomialCoefficient.sym [fun x => x ^ 2] [2] = 1 := by
      exact (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).2.trans (by simp [poly_sample_value])
    have hcd : W.bindDefined Heads.polynomialCoefficient.sym [⟨fun x => x ^ 2, fun _ => True⟩] [2] :=
      (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).1
    have hdd := (hx.2 [⟨fun x => x ^ 2, fun _ => True⟩] []).2 ⟨poly_sample, by simp [poly_sample_value]⟩
    simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdegree hdd hcc hcd
    refine ⟨W, coverageSample, 0, hW, ?_, ?_⟩
    · intro c hc
      simp only [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        coverage_read [coverageSample, W, List.head!, hpoly, hdegree, hdd, hcc, hcd, half_ne_int] at ⊢
    · have h1 : ContinuousAt (fun x : ℂ => 1 + 2*x + x^2) 0 := by fun_prop
      have h2 : ContinuousAt (fun x : ℂ => 2 + x + x^2) 0 := by fun_prop
      filter_upwards [h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
        h2.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with u hu hv
      coverage_read [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, coverageSample, W, List.head!, hu, hv] at ⊢
      exact ⟨Or.inl hu, Or.inl hv⟩
  · intro EI _ env t ht
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ env t ht
    · intro env t hs hdelta
      refine ⟨?_, hs.2⟩
      intro c hc
      change c ∈ discrTest :: rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted.conditions at hc
      rcases List.mem_cons.1 hc with rfl | h
      · coverage_read [discrTest, hdelta] at ⊢
      · exact hs.1 c h
    · intro env t hs hdelta
      have hdeg := hs.1 degreeTest (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeTest, px])
      have hord := hs.1 orderTest (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, orderTest])
      have hPoly := hs.1 polyTest (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, polyTest, px])
      have hc := hs.1 degreeNonzero (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted, degreeNonzero])
      refine ⟨?_, hs.2⟩
      intro c h
      simp only [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrintedAtDistinctQuadraticRoots, rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact hPoly
      · coverage_read [degreeTest] at hdeg ⊢
        simp_all
      · coverage_read [hdelta] at ⊢
      · exact hs.1 _ (by simp [rubi01_02_01_09Rule010PolynomialTimesTwoQuadraticPowersReductionAsPrinted])
      · coverage_read [orderTest] at hord ⊢
        intro hz
        have h := congrArg Complex.re hz
        simp at h
        linarith [hord.2]

theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads (by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient, Heads.polynomialQuotient, Heads.polynomialRemainder])
    let W : HeadInterpretation ℝ := { E with fn := fun _ xs => xs.head! ^ 2, fnDefined := fun _ _ => True }
    have hW : W.Admits HeadSemantics.real rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads := hE
    have hp := (hW Heads.isPolynomial (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
    have hx := (hW Heads.polynomialDegree (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
    have hpoly := (hp [⟨fun x => x ^ 2, fun _ => True⟩] []).2 (poly_sample (𝕜 := ℝ))
    have hdegree : W.bind Heads.polynomialDegree.sym [fun x => x ^ 2] [] = 2 := (hx.1 [fun x => x ^ 2] []).trans (by simp [poly_sample_value])
    have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
    have hcc : W.bind Heads.polynomialCoefficient.sym [fun x => x ^ 2] [2] = 1 := by
      exact (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).2.trans (by simp [poly_sample_value])
    have hcd : W.bindDefined Heads.polynomialCoefficient.sym [⟨fun x => x ^ 2, fun _ => True⟩] [2] :=
      (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).1
    have hdd := (hx.2 [⟨fun x => x ^ 2, fun _ => True⟩] []).2 ⟨poly_sample, by simp [poly_sample_value]⟩
    simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdegree hdd hcc hcd
    refine ⟨W, coverageSample, 0, hW, ?_, ?_⟩
    · intro c hc
      simp only [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        coverage_read [coverageSample, W, List.head!, hpoly, hdegree, hdd, hcc, hcd, half_ne_int] at ⊢
    · have h1 : ContinuousAt (fun x : ℝ => 1 + 2*x + x^2) 0 := by fun_prop
      have h2 : ContinuousAt (fun x : ℝ => 2 + x^2) 0 := by fun_prop
      filter_upwards [h1.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num)), h2.eventually (lt_mem_nhds (show (0 : ℝ) < _ by norm_num))] with u hu hv
      coverage_read [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, coverageSample, W, List.head!, hu, hv] at ⊢
  · intro EI _ env t ht
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ env t ht
    · intro env t hs hdelta
      refine ⟨?_, hs.2⟩
      intro c hc
      change c ∈ discrTest :: rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.conditions at hc
      rcases List.mem_cons.1 hc with rfl | h
      · coverage_read [discrTest, hdelta] at ⊢
      · exact hs.1 c h
    · intro env t hs hdelta
      have hdeg := hs.1 degreeTest (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeTest, px])
      have hord := hs.1 orderTest (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, orderTest])
      have hPoly := hs.1 polyTest (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, polyTest, px])
      have hc := hs.1 degreeNonzero (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeNonzero])
      refine ⟨?_, hs.2⟩
      intro c h
      simp only [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact hPoly
      · coverage_read [degreeTest] at hdeg ⊢
        simp_all
      · coverage_read [hdelta] at ⊢
      · exact hs.1 _ (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted])
      · coverage_read [orderTest] at hord ⊢
        linarith

theorem rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtRepeatedQuadratic, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads (by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient, Heads.polynomialQuotient, Heads.polynomialRemainder])
    let W : HeadInterpretation ℂ := { E with fn := fun _ xs => xs.head! ^ 2, fnDefined := fun _ _ => True }
    have hW : W.Admits HeadSemantics.complex rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads := hE
    have hp := (hW Heads.isPolynomial (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
    have hx := (hW Heads.polynomialDegree (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
    have hpoly := (hp [⟨fun x => x ^ 2, fun _ => True⟩] []).2 (poly_sample (𝕜 := ℂ))
    have hdegree : W.bind Heads.polynomialDegree.sym [fun x => x ^ 2] [] = 2 := (hx.1 [fun x => x ^ 2] []).trans (by simp [poly_sample_value])
    have hC := (hW Heads.polynomialCoefficient (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction.heads]) _ rfl)
    have hcc : W.bind Heads.polynomialCoefficient.sym [fun x => x ^ 2] [2] = 1 := by
      exact (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).2.trans (by simp [poly_sample_value])
    have hcd : W.bindDefined Heads.polynomialCoefficient.sym [⟨fun x => x ^ 2, fun _ => True⟩] [2] :=
      (coefficient_head_eq_polynomial_coeff hC poly_sample 2 Nat.cast_ofNat.symm).1
    have hdd := (hx.2 [⟨fun x => x ^ 2, fun _ => True⟩] []).2 ⟨poly_sample, by simp [poly_sample_value]⟩
    simp only [W, Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hpoly hdegree hdd hcc hcd
    refine ⟨W, coverageSample, 0, hW, ?_, ?_⟩
    · intro c hc
      simp only [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        coverage_read [coverageSample, W, List.head!, hpoly, hdegree, hdd, hcc, hcd, half_ne_int] at ⊢
    · have h1 : ContinuousAt (fun x : ℂ => 1 + 2*x + x^2) 0 := by fun_prop
      have h2 : ContinuousAt (fun x : ℂ => 2 + x^2) 0 := by fun_prop
      filter_upwards [h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])),
        h2.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))] with u hu hv
      coverage_read [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, coverageSample, W, List.head!, hu, hv] at ⊢
      exact ⟨Or.inl hu, Or.inl hv⟩
  · intro EI _ env t ht
    refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "b"^2 + -(4*env "a"*env "c")) ?_ ?_ env t ht
    · intro env t hs hdelta
      refine ⟨?_, hs.2⟩
      intro c hc
      change c ∈ discrTest :: rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted.conditions at hc
      rcases List.mem_cons.1 hc with rfl | h
      · coverage_read [discrTest, hdelta] at ⊢
      · exact hs.1 c h
    · intro env t hs hdelta
      have hdeg := hs.1 degreeTest (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeTest, px])
      have hord := hs.1 orderTest (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, orderTest])
      have hPoly := hs.1 polyTest (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, polyTest, px])
      have hc := hs.1 degreeNonzero (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted, degreeNonzero])
      refine ⟨?_, hs.2⟩
      intro c h
      simp only [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrintedAtDistinctQuadraticRoots, rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact hPoly
      · coverage_read [degreeTest] at hdeg ⊢
        simp_all
      · coverage_read [hdelta] at ⊢
      · exact hs.1 _ (by simp [rubi01_02_01_09Rule012PolynomialTimesQuadraticPowerTimesQuadraticBinomialPowerReductionAsPrinted])
      · coverage_read [orderTest] at hord ⊢
        intro hz
        have h := congrArg Complex.re hz
        simp at h
        linarith [hord.2]

end OSR.Rubi
