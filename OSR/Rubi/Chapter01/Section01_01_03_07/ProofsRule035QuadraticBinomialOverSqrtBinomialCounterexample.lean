module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRule035
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.UniqueSquareRoots

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Heads OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def binomial35SampleReal (_v : String) : ℝ :=
  1

/-- At zero, with both binomial coefficients one, the integrand is defined but the printed result is not. -/
theorem rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.heads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm .real := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℝ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.heads := by
    intro head hm m hv
    have h₀ := hE₀ head hm m hv
    cases m <;> exact h₀
  have K := PowerDerivativeLaws.realWithHeads E
  have pN (u : ℝ) : (PowerExtension.realWithHeads E).pow u 8 = u ^ 8 := by
    simpa using K.pow_int u 8
  have pQuarter (u : ℝ) : (PowerExtension.realWithHeads E).pow u 4 = u ^ 4 := by
    simpa using K.pow_int u 4
  have hnear : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v ^ 8 :=
    (show Continuous (fun v : ℝ => 1 + v ^ 8) by fun_prop).continuousAt.eventually
      (Ioi_mem_nhds (by norm_num))
  have hbody : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update binomial35SampleReal "x" v) rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.body := by
    filter_upwards [hnear] with v ha
    have hn := Real.sqrt_ne_zero'.mpr ha
    norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleReal, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
      pN, K.pow_two, pQuarter, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      intValue?_two_real, ha, hn, le_of_lt]
  have hc : ∀ c ∈ rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) binomial35SampleReal c := by
    norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleReal, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, pQuarter, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_two_real, E]
  have hzero : ¬ (PowerExtension.realWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  have bad := (h.2 E hE binomial35SampleReal hc 0 hbody).1.self_of_nhds
  norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleReal, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, pN, K.pow_two, pQuarter, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, intValue?_two_real, E, hzero] at bad

private def binomial35SampleComplex (_v : String) : ℂ :=
  1

/-- At zero, with both binomial coefficients one, the integrand is defined but the printed result is not. -/
theorem rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.heads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.heads := by
    intro head hm m hv
    have h₀ := hE₀ head hm m hv
    cases m <;> exact h₀
  have K := PowerDerivativeLaws.complexWithHeads E
  have pN (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 8 = u ^ 8 := by
    simpa using K.pow_int u 8
  have pQuarter (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
    simpa using K.pow_int u 4
  have hnear : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 8 ∈ Complex.slitPlane :=
    (show Continuous (fun v : ℂ => 1 + v ^ 8) by fun_prop).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
  have hbody : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update binomial35SampleComplex "x" v) rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.body := by
    filter_upwards [hnear] with v ha
    have hn := sqrt_ne_zero_of_mem_slitPlane ha
    norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleComplex, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
      pN, K.pow_two, pQuarter, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, ha, hn, le_of_lt]
  have hc : ∀ c ∈ rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) binomial35SampleComplex c := by
    norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleComplex, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, pQuarter, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E]
  have hzero : ¬ (PowerExtension.complexWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  have bad := (h.2 E hE binomial35SampleComplex hc 0 hbody).1.self_of_nhds
  norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleComplex, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, pN, K.pow_two, pQuarter, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E, hzero] at bad

/-- At `x = 0` with unit coefficients, the result divides by zero even with principal values. -/
theorem rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.heads rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.heads := by
    intro head hm m hv
    have h₀ := hE₀ head hm m hv
    cases m <;> exact h₀
  have K := PowerDerivativeLaws.complexWithHeads E
  have pN (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 8 = u ^ 8 := by
    simpa using K.pow_int u 8
  have pQuarter (u : ℂ) : (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
    simpa using K.pow_int u 4
  have hnear : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 8 ∈ Complex.slitPlane :=
    (show Continuous (fun v : ℂ => 1 + v ^ 8) by fun_prop).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (Or.inl (by norm_num)))
  have hbody : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update binomial35SampleComplex "x" v) rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.body := by
    filter_upwards [hnear] with v ha
    have hn := sqrt_ne_zero_of_mem_slitPlane ha
    norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleComplex, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
      pN, K.pow_two, pQuarter, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, ha, hn, le_of_lt]
  have hc : ∀ c ∈ rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) binomial35SampleComplex c := by
    norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleComplex, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, pQuarter, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E]
  have hzero : ¬ (PowerExtension.complexWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  have hK : rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm.ConstantsAreOffCuts E binomial35SampleComplex := by
    constants_off_cuts [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleComplex, Complex.cpow_two]
    exact Or.inl (Or.inl (by linarith [complex_sqrt_re_pos (show (2 : ℂ) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff])]))
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE binomial35SampleComplex hK hc 0 hbody).1.self_of_nhds
  norm_num [rubi01_01_03_07Rule035QuadraticBinomialOverSqrtBinomialClosedForm, binomial35SampleComplex, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, pN, K.pow_two, pQuarter, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E, hzero] at bad

end OSR.Rubi
