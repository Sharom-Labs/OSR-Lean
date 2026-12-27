module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules010To053
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt -- shake: keep (power derivative laws)
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Heads OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def binomial33SampleReal (v : String) : ℝ :=
  if v = "c" then (1 - Real.sqrt 3) / 2 else 1

/-- At zero, with both binomial coefficients one, the integrand is defined but the printed result is not. -/
theorem rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.heads rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm .real := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℝ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.heads := by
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
      (PowerExtension.realWithHeads E) (Function.update binomial33SampleReal "x" v) rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.body := by
    filter_upwards [hnear] with v ha
    have hn := Real.sqrt_ne_zero'.mpr ha
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleReal, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
      pN, K.pow_two, pQuarter, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      intValue?_two_real, ha, hn, le_of_lt]
  have hp : (PowerExtension.realWithHeads E).powDefined 1 (1 / 3) := .inl (by norm_num)
  have hpow : (PowerExtension.realWithHeads E).pow 1 (1 / 3) = 1 := Real.one_rpow _
  have hsq : √(3 : ℝ) ≠ 1 := by
    intro h1
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [h1] at h3
    norm_num at h3
  have hc : ∀ c ∈ rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) binomial33SampleReal c := by
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleReal, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, pQuarter, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_two_real, E, hp, hpow, sub_ne_zero.mpr (Ne.symm hsq)]
    ring
  have hzero : ¬ (PowerExtension.realWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  have bad := (h.2 E hE binomial33SampleReal hc 0 hbody).1.self_of_nhds
  norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleReal, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, pN, K.pow_two, pQuarter, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, intValue?_two_real, E, hzero] at bad

private def binomial33SampleComplex (v : String) : ℂ :=
  if v = "c" then (1 - ComplexFunctions.sqrt 3) / 2 else 1

/-- At zero, with both binomial coefficients one, the integrand is defined but the printed result is not. -/
theorem rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.heads rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.heads := by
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
      (PowerExtension.complexWithHeads E) (Function.update binomial33SampleComplex "x" v) rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.body := by
    filter_upwards [hnear] with v ha
    have hn := sqrt_ne_zero_of_mem_slitPlane ha
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleComplex, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
      pN, K.pow_two, pQuarter, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, ha, hn, le_of_lt]
  have hp : (PowerExtension.complexWithHeads E).powDefined 1 (1 / 3) := .inl (Or.inl (by norm_num))
  have hpow : (PowerExtension.complexWithHeads E).pow 1 (1 / 3) = 1 := Complex.one_cpow _
  have hsq : ComplexFunctions.sqrt 3 ≠ 1 := by
    rw [complex_sqrt_three]
    exact_mod_cast (show √(3 : ℝ) ≠ 1 by
      intro h1
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      rw [h1] at h3
      norm_num at h3)
  have hc : ∀ c ∈ rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) binomial33SampleComplex c := by
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleComplex, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, pQuarter, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E, hp, hpow, sub_ne_zero.mpr (Ne.symm hsq)]
    ring
  have hzero : ¬ (PowerExtension.complexWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  have bad := (h.2 E hE binomial33SampleComplex hc 0 hbody).1.self_of_nhds
  norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleComplex, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, pN, K.pow_two, pQuarter, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E, hzero] at bad

theorem rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.heads rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm .complex := by
  intro h
  obtain ⟨E₀, hE₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.heads := by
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
      (PowerExtension.complexWithHeads E) (Function.update binomial33SampleComplex "x" v) rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.body := by
    filter_upwards [hnear] with v ha
    have hn := sqrt_ne_zero_of_mem_slitPlane ha
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleComplex, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
      pN, K.pow_two, pQuarter, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_two_complex, ha, hn, le_of_lt]
  have hp : (PowerExtension.complexWithHeads E).powDefined 1 (1 / 3) := .inl (Or.inl (by norm_num))
  have hpow : (PowerExtension.complexWithHeads E).pow 1 (1 / 3) = 1 := Complex.one_cpow _
  have hsq : ComplexFunctions.sqrt 3 ≠ 1 := by
    rw [complex_sqrt_three]
    exact_mod_cast (show √(3 : ℝ) ≠ 1 by
      intro h1
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      rw [h1] at h3
      norm_num at h3)
  have hc : ∀ c ∈ rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) binomial33SampleComplex c := by
    norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleComplex, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, pQuarter, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E, hp, hpow, sub_ne_zero.mpr (Ne.symm hsq)]
    ring
  have hzero : ¬ (PowerExtension.complexWithHeads E).powDefined 0 (-1) := fun hz =>
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr hz)) rfl
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE binomial33SampleComplex (by constants_off_cuts [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleComplex]) hc 0 hbody).1.self_of_nhds
  norm_num [rubi01_01_03_07Rule033QuarticBinomialOverSqrtBinomialClosedForm, binomial33SampleComplex, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, K.pow_neg_one, pN, K.pow_two, pQuarter, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, E, hzero] at bad

end OSR.Rubi
