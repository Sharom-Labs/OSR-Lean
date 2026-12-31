module

public import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsForQuarticEllipticRationalWeight
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.WrittenQuarticEllipticWitness

@[expose] public section

/-! # The zero divisor in the written quartic-binomial expansion

The written balances and rational root test do not force `a*e - d*sqrt(-a*c)`
to be nonzero. Divide the rational weight directly instead, retaining the
same radical and original source domain.
-/

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample QuarticRationalWeight
open OSR.Toolkit.WrittenQuarticEllipticWitness (real_positive_near complex_slit_near)

/-- Keep the literal result and its four written tests. -/
def rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion with
    id := rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.id ++ "AsPrinted"
    conditions := rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions.take 4 }

def quarticDivisorWitness {K : Type} [Ring K] (s : String) : K :=
  if s = "c" then -1 else if s = "B" then 2 else 1

local macro "read_divisor_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, CoverageReading.real, rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted, rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,
    quarticDivisorWitness, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, Real.rpow_neg_one, Real.sqrt_one, intValue?_eq_some_iff])

local macro "read_divisor_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted, rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion,
    quarticDivisorWitness, HasValueOffCuts, ConditionHoldsWithPrincipalValues, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    PrincipalDomain.complex, evalWithPowers, Expr.variesWith, Expr.varList, intValue?_eq_some_iff,
    Function.update, Complex.cpow_natCast, Complex.cpow_neg_one, complex_sqrt_one,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles])

private theorem divisor_source_real :
    (CoverageReading.real .none).SourceAt rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted quarticDivisorWitness 0 := by
  refine ⟨?_, ?_⟩
  · norm_num [CoverageReading.real, rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted,
      rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, quarticDivisorWitness,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
      PowerExtension.real, Real.sqrt_one, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [real_positive_near 1 0 (-1) 0 (by norm_num)] with t ht
    simp only [zero_mul, add_zero, neg_mul, one_mul] at ht
    have hd : 0 < 1 + t^2 := by positivity
    read_divisor_real [ht, ht.le, ht.ne', (Real.sqrt_pos.2 ht).ne', hd.ne']

private theorem divisor_source_complex :
    (CoverageReading.complex .none).SourceAt rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted quarticDivisorWitness 0 := by
  have hd : ContinuousAt (fun t : ℂ => 1+t^2) 0 := by fun_prop
  have hdz : ∀ᶠ t in 𝓝 (0 : ℂ), 1+t^2 ≠ 0 := hd.eventually_ne (by norm_num)
  refine ⟨?_, ?_⟩
  · read_divisor_complex [Complex.slitPlane]
    exact ⟨1, by norm_num⟩
  · filter_upwards [complex_slit_near 1 0 (-1) 0 (by norm_num), hdz] with t ht hd
    simp only [zero_mul, add_zero, neg_mul, one_mul] at ht
    have hq := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero ht)
    read_divisor_complex [ht, hd, hq, Complex.slitPlane_ne_zero ht]

/-- At `a=d=e=A=1, c=-1, B=2` the written tests hold and the source is
regular near `x=0`, but the printed coefficient divides by `1 - sqrt(1)`. -/
theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted)
    rfl ?_ quarticDivisorWitness 0 divisor_source_real.1 divisor_source_real.2 ?_
  · simp [rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted, rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, List.lookup]
  · intro Φ
    read_divisor_real [assignmentWithIntegralValues, List.lookup]

/-- At `a=d=e=A=1, c=-1, B=2` the written tests hold and the source is
regular near `x=0`, but the printed coefficient divides by `1 - sqrt(1)`. -/
theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted)
    rfl ?_ quarticDivisorWitness 0 divisor_source_complex.1 divisor_source_complex.2 ?_
  · simp [rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted, rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, List.lookup]
  · intro Φ
    read_divisor_complex [assignmentWithIntegralValues, List.lookup]

/-- The two rational-weight variants cover the whole written source domain. -/
theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted_covered_by_variants_real :
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByConstantWeightSplit, rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByRationalWeightDivision] .real := by
  refine ⟨by simp, ?_, ⟨.none, (quarticDivisorWitness : String → ℝ), 0, by simp [HeadInterpretation.Admits], divisor_source_real⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "e")
    · intro env t h he
      refine ⟨?_, h.2⟩
      intro condition hc
      have hc' : condition = constantTest := List.mem_singleton.1 hc
      subst condition
      exact ⟨trivial, trivial, by simpa [constantTest, v, z, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using he⟩
    · intro env t h he
      refine ⟨?_, h.2⟩
      intro condition hc
      have hc' : condition = divideTest := List.mem_singleton.1 hc
      subst condition
      exact ⟨trivial, trivial, by simpa [divideTest, v, z, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using he⟩

/-- The two rational-weight variants cover the whole written source domain. -/
theorem rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted_covered_by_variants_complex :
    rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionAsPrinted.CoveredByVariants [] [rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByConstantWeightSplit, rubi01_02_02_07Rule012QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansionByRationalWeightDivision] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (quarticDivisorWitness : String → ℂ), 0, by simp [HeadInterpretation.Admits], divisor_source_complex⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "e")
    · intro env t h he
      refine ⟨?_, h.2⟩
      intro condition hc
      have hc' : condition = constantTest := List.mem_singleton.1 hc
      subst condition
      exact ⟨trivial, trivial, by simpa [constantTest, v, z, evalWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using he⟩
    · intro env t h he
      refine ⟨?_, h.2⟩
      intro condition hc
      have hc' : condition = divideTest := List.mem_singleton.1 hc
      subst condition
      exact ⟨trivial, trivial, by simpa [divideTest, v, z, evalWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] using he⟩

end OSR.Rubi
