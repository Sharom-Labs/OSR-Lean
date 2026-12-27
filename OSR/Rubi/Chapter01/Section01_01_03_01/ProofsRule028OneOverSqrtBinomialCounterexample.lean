module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules014To055AndUnreleasedRule065AndVersion4_16Rules050To051
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Heads OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def binomial28SampleReal (_v : String) : ℝ :=
  1

/-- At zero, with both binomial coefficients one, the integrand is defined but the printed result is not. -/
theorem rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.heads rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm .real := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℝ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.heads := by
    intro head hm m hv
    have h₀ := hE₀ head hm m hv
    cases m <;> exact h₀
  have K := PowerDerivativeLaws.realWithHeads E
  have pN (u : ℝ) : (PowerExtension.realWithHeads E).pow u 6 = u ^ 6 := by
    simpa using K.pow_int u 6
  have pQuarter (u : ℝ) : (PowerExtension.realWithHeads E).pow u 4 = u ^ 4 := by
    simpa using K.pow_int u 4
  have hnear : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v ^ 6 :=
    (show Continuous (fun v : ℝ => 1 + v ^ 6) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds (by norm_num))
  have hbody : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update binomial28SampleReal "x" v) rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.body := by
    filter_upwards [hnear] with v ha
    have hn := Real.sqrt_ne_zero'.mpr ha
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleReal, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
      pN, K.pow_two, pQuarter, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      intValue?_two_real, ha, hn, le_of_lt]
  have hc : ∀ c ∈ rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) binomial28SampleReal c := by
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleReal, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, pQuarter, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_two_real, E]
  have hzero : ¬ (PowerExtension.realWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  have bad := (h.2 E hE binomial28SampleReal hc 0 hbody).1.self_of_nhds
  norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleReal, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, pN, K.pow_two, pQuarter, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, intValue?_two_real, E, hzero] at bad

private def binomial28SampleComplex (_v : String) : ℂ :=
  1

/-- At zero, with both binomial coefficients one, the integrand is defined but the printed result is not. -/
theorem rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.heads rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.heads := by
    intro head hm m hv
    have h₀ := hE₀ head hm m hv
    cases m <;> exact h₀
  have K := PowerDerivativeLaws.complexWithHeads E
  have pN (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 6 = u ^ 6 := by
    simpa using K.pow_int u 6
  have pQuarter (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
    simpa using K.pow_int u 4
  have hnear : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 6 ∈ Complex.slitPlane :=
    (show Continuous (fun v : ℂ => 1 + v ^ 6) by fun_prop).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
  have hbody : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update binomial28SampleComplex "x" v) rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.body := by
    filter_upwards [hnear] with v ha
    have hn := sqrt_ne_zero_of_mem_slitPlane ha
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleComplex, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
      pN, K.pow_two, pQuarter, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, ha, hn, le_of_lt]
  have hc : ∀ c ∈ rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) binomial28SampleComplex c := by
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleComplex, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, pQuarter, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E]
  have hzero : ¬ (PowerExtension.complexWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  have bad := (h.2 E hE binomial28SampleComplex hc 0 hbody).1.self_of_nhds
  norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleComplex, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, pN, K.pow_two, pQuarter, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E, hzero] at bad

theorem rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.heads rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.heads := by
    intro head hm m hv
    have h₀ := hE₀ head hm m hv
    cases m <;> exact h₀
  have K := PowerDerivativeLaws.complexWithHeads E
  have pN (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 6 = u ^ 6 := by
    simpa using K.pow_int u 6
  have pQuarter (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
    simpa using K.pow_int u 4
  have hnear : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 6 ∈ Complex.slitPlane :=
    (show Continuous (fun v : ℂ => 1 + v ^ 6) by fun_prop).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
  have hbody : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update binomial28SampleComplex "x" v) rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.body := by
    filter_upwards [hnear] with v ha
    have hn := sqrt_ne_zero_of_mem_slitPlane ha
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleComplex, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
      pN, K.pow_two, pQuarter, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, ha, hn, le_of_lt]
  have hc : ∀ c ∈ rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) binomial28SampleComplex c := by
    norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleComplex, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, pQuarter, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E]
  have hzero : ¬ (PowerExtension.complexWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE binomial28SampleComplex (by constants_off_cuts [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleComplex]) hc 0 hbody).1.self_of_nhds
  norm_num [rubi01_01_03_01Rule028OneOverSqrtBinomialClosedForm, binomial28SampleComplex, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, pN, K.pow_two, pQuarter, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E, hzero] at bad

end OSR.Rubi
