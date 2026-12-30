module

public import OSR.Rubi.Chapter01.Section01_03_03.ProofsPolynomialShiftOnNonconstantPolynomial
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.IntegerLiterals

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Polynomial Filter Topology

def centeringDegreeBound : Condition := .gt (writtenDegree "Pn") (.int 2)

private theorem real_degree_ne {E : HeadInterpretation ℝ} {env : String → ℝ}
    (h : (CoverageReading.real E).condition env centeringDegreeBound) :
    (CoverageReading.real E).condition env (.ne (writtenDegree "Pn") (.int 0)) := by
  simp only [CoverageReading.real, centeringDegreeBound, ConditionHoldsWithPowers] at h ⊢
  refine ⟨h.1, trivial, ?_⟩
  simp only [evalWithPowers, Int.cast_zero]
  have ha : (2 : ℝ) < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (writtenDegree "Pn") := h.2.2
  exact ne_of_gt (lt_trans (by norm_num) ha)

private theorem complex_degree_ne {E : HeadInterpretation ℂ} {env : String → ℂ}
    (h : (CoverageReading.complex E).condition env centeringDegreeBound) :
    (CoverageReading.complex E).condition env (.ne (writtenDegree "Pn") (.int 0)) := by
  simp only [CoverageReading.complex, centeringDegreeBound, ConditionHoldsWithPrincipalValues] at h ⊢
  refine ⟨h.1, trivial, ?_⟩
  simp only [evalWithPowers, Int.cast_zero]
  have ha : (2 : ℝ) < (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (writtenDegree "Pn")).re := h.2.2.2.2
  intro hz
  rw [hz, Complex.zero_re] at ha
  norm_num at ha

/-- A broader source than the printed rule: retain the written polynomial and degree
    tests, without restricting the proof to polynomials selected after centering. -/
def rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree : CalculusRule := { rubi01_03_03Rule008PolynomialPowerSubstitution with
  id := "integration.rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree"
  conditions := [polynomialTest "Pn", centeringDegreeBound] }

noncomputable def rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree.heads : List HeadSemantics := rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads

private theorem shift008_real_applies {E : HeadInterpretation ℝ} {env : String → ℝ} {t : ℝ}
    (h : (CoverageReading.real E).SourceAt rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree env t) :
    (CoverageReading.real E).AppliesAt rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial env t := by
  refine ⟨?_, h.2⟩
  intro c hc
  simp only [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h.1 _ (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree])
  · exact real_degree_ne (h.1 _ (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree]))

private theorem shift008_complex_applies {E : HeadInterpretation ℂ} {env : String → ℂ} {t : ℂ}
    (h : (CoverageReading.complex E).SourceAt rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree env t) :
    (CoverageReading.complex E).AppliesAt rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial env t := by
  refine ⟨?_, h.2⟩
  intro c hc
  simp only [rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h.1 _ (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree])
  · exact complex_degree_ne (h.1 _ (by simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree]))

/-- A broader source than the printed rule: retain the written polynomial and degree
    tests, without restricting the proof to polynomials selected after centering. -/
def rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree : CalculusRule := { rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution with
  id := "integration.rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree"
  conditions := [polynomialTest "Pn", polynomialTest "Qx", centeringDegreeBound] }

noncomputable def rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree.heads : List HeadSemantics := rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads

private theorem shift011_real_applies {E : HeadInterpretation ℝ} {env : String → ℝ} {t : ℝ}
    (h : (CoverageReading.real E).SourceAt rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree env t) :
    (CoverageReading.real E).AppliesAt rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial env t := by
  refine ⟨?_, h.2⟩
  intro c hc
  simp only [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact h.1 _ (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree])
  · exact h.1 _ (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree])
  · exact real_degree_ne (h.1 _ (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree]))

private theorem shift011_complex_applies {E : HeadInterpretation ℂ} {env : String → ℂ} {t : ℂ}
    (h : (CoverageReading.complex E).SourceAt rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree env t) :
    (CoverageReading.complex E).AppliesAt rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial env t := by
  refine ⟨?_, h.2⟩
  intro c hc
  simp only [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact h.1 _ (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree])
  · exact h.1 _ (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree])
  · exact complex_degree_ne (h.1 _ (by simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree]))

private noncomputable def centeredSample {𝕜 : Type} [Field 𝕜] : 𝕜[X] := (X + 1)^3 + 1

private noncomputable def sampleHeads (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] : HeadInterpretation 𝕜 :=
  { HeadInterpretation.ofList [(isPolynomial.sym, isPolynomialMeaning),
      (polynomialDegree.sym, polynomialDegreeMeaning),
      (polynomialCoefficient.sym, polynomialCoefficientMeaning)] with
    fn := fun f vs => if f = "Pn" then centeredSample.eval (vs.headD 0) else 1
    fnDefined := fun _ _ => True }

private theorem centeredSample_degree {𝕜 : Type} [Field 𝕜] : (centeredSample : 𝕜[X]).natDegree = 3 := by
  have hn : ((X + 1 : 𝕜[X])^3).natDegree = 3 := by simp [natDegree_pow, natDegree_X_add_C]
  rw [centeredSample, natDegree_add_eq_left_of_natDegree_lt (by simp [hn])]
  exact hn

private theorem centeredSample_poly {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] :
    polynomialOfFunction (fun v : 𝕜 => centeredSample.eval v) = centeredSample :=
  polynomialOfFunction_eq fun _ => rfl

private theorem centeredSample_isPoly {𝕜 : Type} [Field 𝕜] :
    IsPolynomialFunction (⟨fun v : 𝕜 => centeredSample.eval v, fun _ => True⟩ : PartialFunction 𝕜) :=
  ⟨centeredSample, fun _ => ⟨trivial, rfl⟩⟩

private theorem sampleOne_isPoly {𝕜 : Type} [Field 𝕜] :
    IsPolynomialFunction (⟨fun _ : 𝕜 => 1, fun _ => True⟩ : PartialFunction 𝕜) :=
  ⟨1, by simp⟩

private theorem centeredSample_ne {𝕜 : Type} [Field 𝕜] : (centeredSample : 𝕜[X]) ≠ 0 := by
  intro h
  have hd := centeredSample_degree (𝕜 := 𝕜)
  rw [h, natDegree_zero] at hd
  omega

private theorem centeredSample_near_one {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] :
    ∀ᶠ v in 𝓝 (1 : 𝕜), centeredSample.eval v ≠ 0 := by
  have hc : Continuous (fun v : 𝕜 => centeredSample.eval v) := by
    simp only [centeredSample, eval_add, eval_pow, eval_X, eval_one]
    fun_prop
  exact (hc.isOpen_preimage _ isOpen_ne).mem_nhds
    (show centeredSample.eval (1 : 𝕜) ≠ 0 by norm_num [centeredSample])

private theorem shift008_real_source : ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ),
    E.Admits HeadSemantics.real rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree.heads ∧
    (CoverageReading.real E).SourceAt rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree env t := by
  refine ⟨sampleHeads ℝ, fun _ => -1, 1, ?_, ?_, ?_⟩
  · simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree.heads, rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule008PolynomialPowerSubstitution.heads,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, sampleHeads, HeadInterpretation.ofList,
      lookupMeaning, isPolynomial, polynomialDegree, polynomialCoefficient,
      isPolynomialMeaning, polynomialDegreeMeaning, polynomialCoefficientMeaning]
  · intro c hc
    simp only [rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      norm_num [CoverageReading.real, ConditionHoldsWithPowers, centeringDegreeBound, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers,
        DefinedSomewhere, DefinedArguments, evalBodiesAsFunctions, evalArguments, evalArgumentsWithPowers, evalWithPowers,
        Defined, evalBodies, eval, isPolynomial, isPolynomialMeaning, polynomialTest, degreePolynomial, writtenDegree,
        polynomialDegree, polynomialDegreeMeaning, sampleHeads, HeadInterpretation.ofList, lookupMeaning,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads, Function.update,
        centeredSample_degree, centeredSample_poly, centeredSample_isPoly, centeredSample_ne, sampleOne_isPoly]
  · filter_upwards [centeredSample_near_one (𝕜 := ℝ)] with x hx
    norm_num [CoverageReading.real, rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree, rubi01_03_03Rule008PolynomialPowerSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, Function.update, sampleHeads, PowerExtension.realWithHeads, PowerExtension.real,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, CalculusRule.varyingVariables, Expr.variesWith,
      Expr.varList, hx, show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩]

/-- The nonconstant-polynomial case already covers the written degree range. -/
theorem rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree.heads [rubi01_03_03Rule008PolynomialPowerSubstitution, rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial] .real := by
  refine ⟨by simp, ?_, shift008_real_source, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial, by simp, shift008_real_applies h⟩

private theorem shift008_complex_source : ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
    E.Admits HeadSemantics.complex rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree.heads ∧
    (CoverageReading.complex E).SourceAt rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree env t := by
  refine ⟨sampleHeads ℂ, fun _ => -1, 1, ?_, ?_, ?_⟩
  · simp [rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree.heads, rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule008PolynomialPowerSubstitution.heads,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, sampleHeads, HeadInterpretation.ofList,
      lookupMeaning, isPolynomial, polynomialDegree, polynomialCoefficient,
      isPolynomialMeaning, polynomialDegreeMeaning, polynomialCoefficientMeaning]
  · intro c hc
    simp only [rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, centeringDegreeBound, HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, HasValueOffCuts,
        DefinedSomewhere, DefinedArguments, evalBodiesAsFunctions, evalArguments, evalArgumentsWithPowers, evalWithPowers,
        Defined, evalBodies, eval, isPolynomial, isPolynomialMeaning, polynomialTest, degreePolynomial, writtenDegree,
        polynomialDegree, polynomialDegreeMeaning, sampleHeads, HeadInterpretation.ofList, lookupMeaning,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads, Function.update,
        centeredSample_degree, centeredSample_poly, centeredSample_isPoly, centeredSample_ne, sampleOne_isPoly]
  · filter_upwards [centeredSample_near_one (𝕜 := ℂ)] with x hx
    norm_num [CoverageReading.complex, rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree, rubi01_03_03Rule008PolynomialPowerSubstitution, HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, HasValueOffCuts,
      evalWithPowers, evalArgumentsWithPowers, Function.update, sampleHeads, PowerExtension.complexWithHeads, PowerExtension.complex,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, CalculusRule.varyingVariables, Expr.variesWith,
      Expr.varList, hx, show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩]

/-- The nonconstant-polynomial case already covers the written degree range. -/
theorem rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree rubi01_03_03Rule008PolynomialPowerSubstitutionOnWrittenDegree.heads [rubi01_03_03Rule008PolynomialPowerSubstitution, rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial] .complex := by
  refine ⟨by simp, ?_, shift008_complex_source, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_03_03Rule008PolynomialPowerSubstitutionOnNonconstantPolynomial, by simp, shift008_complex_applies h⟩

private theorem shift011_real_source : ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ),
    E.Admits HeadSemantics.real rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree.heads ∧
    (CoverageReading.real E).SourceAt rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree env t := by
  refine ⟨sampleHeads ℝ, fun _ => -1, 1, ?_, ?_, ?_⟩
  · simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, sampleHeads, HeadInterpretation.ofList,
      lookupMeaning, isPolynomial, polynomialDegree, polynomialCoefficient,
      isPolynomialMeaning, polynomialDegreeMeaning, polynomialCoefficientMeaning]
  · intro c hc
    simp only [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      norm_num [CoverageReading.real, ConditionHoldsWithPowers, centeringDegreeBound, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers,
        DefinedSomewhere, DefinedArguments, evalBodiesAsFunctions, evalArguments, evalArgumentsWithPowers, evalWithPowers,
        Defined, evalBodies, eval, isPolynomial, isPolynomialMeaning, polynomialTest, degreePolynomial, writtenDegree,
        polynomialDegree, polynomialDegreeMeaning, sampleHeads, HeadInterpretation.ofList, lookupMeaning,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads, Function.update,
        centeredSample_degree, centeredSample_poly, centeredSample_isPoly, centeredSample_ne, sampleOne_isPoly]
  · filter_upwards [centeredSample_near_one (𝕜 := ℝ)] with x hx
    norm_num [CoverageReading.real, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, Function.update, sampleHeads, PowerExtension.realWithHeads, PowerExtension.real,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, CalculusRule.varyingVariables, Expr.variesWith,
      Expr.varList, hx, show ∃ k : ℤ, (-1 : ℝ) = k from ⟨-1, by norm_num⟩]

/-- The nonconstant-polynomial case already covers the written degree range. -/
theorem rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree.heads [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial] .real := by
  refine ⟨by simp, ?_, shift011_real_source, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial, by simp, shift011_real_applies h⟩

private theorem shift011_complex_source : ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
    E.Admits HeadSemantics.complex rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree.heads ∧
    (CoverageReading.complex E).SourceAt rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree env t := by
  refine ⟨sampleHeads ℂ, fun _ => -1, 1, ?_, ?_, ?_⟩
  · simp [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial.heads, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution.heads,
      HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, sampleHeads, HeadInterpretation.ofList,
      lookupMeaning, isPolynomial, polynomialDegree, polynomialCoefficient,
      isPolynomialMeaning, polynomialDegreeMeaning, polynomialCoefficientMeaning]
  · intro c hc
    simp only [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      norm_num [CoverageReading.complex, ConditionHoldsWithPrincipalValues, centeringDegreeBound, HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, HasValueOffCuts,
        DefinedSomewhere, DefinedArguments, evalBodiesAsFunctions, evalArguments, evalArgumentsWithPowers, evalWithPowers,
        Defined, evalBodies, eval, isPolynomial, isPolynomialMeaning, polynomialTest, degreePolynomial, writtenDegree,
        polynomialDegree, polynomialDegreeMeaning, sampleHeads, HeadInterpretation.ofList, lookupMeaning,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads, Function.update,
        centeredSample_degree, centeredSample_poly, centeredSample_isPoly, centeredSample_ne, sampleOne_isPoly]
  · filter_upwards [centeredSample_near_one (𝕜 := ℂ)] with x hx
    norm_num [CoverageReading.complex, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution, HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalBodiesOffCuts, HasValueOffCuts,
      evalWithPowers, evalArgumentsWithPowers, Function.update, sampleHeads, PowerExtension.complexWithHeads, PowerExtension.complex,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, CalculusRule.varyingVariables, Expr.variesWith,
      Expr.varList, hx, show ∃ k : ℤ, (-1 : ℂ) = k from ⟨-1, by norm_num⟩]

/-- The nonconstant-polynomial case already covers the written degree range. -/
theorem rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnWrittenDegree.heads [rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitution, rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial] .complex := by
  refine ⟨by simp, ?_, shift011_complex_source, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_03_03Rule011PolynomialPowerTimesPolynomialSubstitutionOnNonconstantPolynomial, by simp, shift011_complex_applies h⟩

end OSR.Rubi
