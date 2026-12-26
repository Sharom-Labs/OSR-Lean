module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedOffCutConjugateRadicands
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules031To050WithPowersOfCscAndLinearInCsc
public import OSR.Toolkit.NoInstance
import OSR.Toolkit.NoInstanceVariant

@[expose] public section

/-! # Section 4.5 (secant and cosecant): rules with no instance. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi

theorem rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitution_no_real_instance : rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitution.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hp
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hp
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  have hq := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hq
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hq
  have h3 := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h3
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h3
  have n_b := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_b
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_b
  simp only [rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k1 : 0 < env "a" + env "b"*RealFunctions.csc (env "e" + env "f"*t) := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have k2 : 0 < env "d"*RealFunctions.csc (env "e" + env "f"*t) := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hq] at hv
  have s1 : 1 ≤ (RealFunctions.csc (env "e" + env "f"*t))^2 := by
    have h0 : Real.sin (env "e" + env "f"*t) ≠ 0 := by
      intro h
      simp [RealFunctions.csc, h] at k2
    have : (RealFunctions.csc (env "e" + env "f"*t))^2 = (Real.sin (env "e" + env "f"*t)^2)⁻¹ := by simp [RealFunctions.csc]
    rw [this]
    exact (one_le_inv₀ (by positivity)).2 (Real.sin_sq_le_one _)
  have bd : env "b"*env "d" < 0 := by
    have : env "a"*env "d"*(env "b")⁻¹*(env "b"^2) < 0 := mul_neg_of_neg_of_pos h3.2 (by positivity)
    have e : env "a"*env "d"*(env "b")⁻¹*(env "b"^2) = env "a"*(env "b"*env "d") := by field_simp
    rw [e] at this
    by_contra hh
    nlinarith [mul_nonneg h2.le (not_lt.1 hh)]
  have bs : env "b"*RealFunctions.csc (env "e" + env "f"*t) < 0 := by
    by_contra hh
    nlinarith [mul_nonneg (not_lt.1 hh) k2.le, mul_pos (neg_pos.2 bd) (show 0 < (RealFunctions.csc (env "e" + env "f"*t))^2 by linarith)]
  have : (env "a")^2 ≤ (env "b"*RealFunctions.csc (env "e" + env "f"*t))^2 := by
    have e : (env "a")^2 = (env "b")^2 := by linarith
    rw [e, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (env "b")) (sub_nonneg.2 s1)]
  nlinarith

theorem rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected_no_real_instance : rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitutionCorrected.NoRealInstance [] :=
  rubi04_05_01_02Rule040PowerOfLinearInCscTimesCscPowerSubstitution_no_real_instance.of_conditions_subset rfl rfl (List.Subset.refl _)

end OSR.Rubi
