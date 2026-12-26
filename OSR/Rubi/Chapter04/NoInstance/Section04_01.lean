module

public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules014To022
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules024To099
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsIsotropicTrigHypergeometric
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRules001To025OfPowerOfLinearInCosAndSin
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules007To008
public import OSR.Rubi.Chapter04.Section04_01_06.StatedOffCutLogarithms
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules004To018
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules021To023
public import OSR.Toolkit.NoInstance
import OSR.Toolkit.NoInstanceVariant

@[expose] public section

/-! # Section 4.1 (sine and cosine): rules with no instance. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi

theorem rubi04_01_01_01Rule022PowerOfLinearInSinRewriting_no_real_instance : rubi04_01_01_01Rule022PowerOfLinearInSinRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  have hi := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hi
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hi
  simp only [rubi04_01_01_01Rule022PowerOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have hp : ∀ k : ℤ, ¬ env "n" = k := fun k h => hi (2*k) (by rw [h]; push_cast; ring)
  have k : 0 < env "a" + env "b"*Real.sin (env "c" + env "d"*t) := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have a0 : env "a" ≤ 0 := h2.elim le_of_lt fun h => by linarith
  have : (env "b"*Real.sin (env "c" + env "d"*t))^2 ≤ (env "a")^2 := by
    have e : (env "a")^2 = (env "b")^2 := by linarith
    rw [e, mul_pow]
    nlinarith [Real.sin_sq_le_one (env "c" + env "d"*t), mul_nonneg (sq_nonneg (env "b")) (sub_nonneg.2 (Real.sin_sq_le_one (env "c" + env "d"*t)))]
  nlinarith

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting_no_real_instance : rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hp
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hp
  simp only [rubi04_01_02_01Rule054PowerOfLinearInSinTimesSinPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "a" + env "b"*Real.sin (env "e" + env "f"*t) := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have a0 : env "a" ≤ 0 := h2.elim le_of_lt fun h => by linarith
  have : (env "b"*Real.sin (env "e" + env "f"*t))^2 ≤ (env "a")^2 := by
    have e : (env "a")^2 = (env "b")^2 := by linarith
    rw [e, mul_pow]
    nlinarith [Real.sin_sq_le_one (env "e" + env "f"*t), mul_nonneg (sq_nonneg (env "b")) (sub_nonneg.2 (Real.sin_sq_le_one (env "e" + env "f"*t)))]
  nlinarith

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm_no_real_instance : rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate_no_real_instance : rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormNondegenerate.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction_no_real_instance : rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction_no_real_instance : rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction_no_real_instance : rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction_no_real_instance : rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting_no_real_instance : rubi04_01_05Rule021SinPowerTimesPowerOfLinearInCosAndSinRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting_no_real_instance : rubi04_01_05Rule022CosPowerTimesPowerOfLinearInCosAndSinRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting_no_real_instance : rubi04_01_05Rule040CosPowerTimesSinPowerTimesPowerOfLinearInCosAndSinRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rubi04_01_05Rule008PowerOfLinearInCosAndSinRewriting_no_real_instance : rubi04_01_05Rule008PowerOfLinearInCosAndSinRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  rcases h1 with h | h
  · nlinarith [sq_nonneg (env "a"), sq_nonneg (env "b")]
  · exact h2 (by linarith)

theorem rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm_no_real_instance : rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts_no_real_instance :
    rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.NoRealInstance [] :=
  rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm_no_real_instance.of_conditions_subset rfl rfl (fun _ h => h)

theorem rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm_no_real_instance : rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts_no_real_instance :
    rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormAwayFromBranchCuts.NoRealInstance [] :=
  rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm_no_real_instance.of_conditions_subset rfl rfl (fun _ h => h)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution_no_real_instance : rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution_no_real_instance : rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewriting_no_real_instance : rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h0 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h0
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h0
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  simp only [rubi04_01_06Rule008SqrtOfLinearInCosAndSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 ≤ env "a" + env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t) := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have r0 := Real.sqrt_nonneg (env "b"^2 + env "c"^2)
  have r2 := Real.sq_sqrt (show 0 ≤ env "b"^2 + env "c"^2 by positivity)
  have le : env "a" + √(env "b"^2 + env "c"^2) ≤ 0 := by
    rcases h1.2 with h | h <;> linarith
  have cs : (env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t))^2 ≤ env "b"^2 + env "c"^2 := by
    nlinarith [sq_nonneg (env "b"*Real.sin (env "d" + env "e"*t) - env "c"*Real.cos (env "d" + env "e"*t)), Real.sin_sq_add_cos_sq (env "d" + env "e"*t)]
  have up : env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t) ≤ √(env "b"^2 + env "c"^2) := Real.le_sqrt_of_sq_le cs
  have eq : env "a" = -√(env "b"^2 + env "c"^2) := by linarith
  exact h0 (by rw [eq]; linarith [r2, neg_sq (√(env "b"^2 + env "c"^2))])

theorem rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewriting_no_real_instance : rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h0 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h0
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h0
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  simp only [rubi04_01_06Rule018OneOverSqrtOfLinearInCosAndSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 ≤ env "a" + env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t) := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have r0 := Real.sqrt_nonneg (env "b"^2 + env "c"^2)
  have r2 := Real.sq_sqrt (show 0 ≤ env "b"^2 + env "c"^2 by positivity)
  have le : env "a" + √(env "b"^2 + env "c"^2) ≤ 0 := by
    rcases h1.2 with h | h <;> linarith
  have cs : (env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t))^2 ≤ env "b"^2 + env "c"^2 := by
    nlinarith [sq_nonneg (env "b"*Real.sin (env "d" + env "e"*t) - env "c"*Real.cos (env "d" + env "e"*t)), Real.sin_sq_add_cos_sq (env "d" + env "e"*t)]
  have up : env "b"*Real.cos (env "d" + env "e"*t) + env "c"*Real.sin (env "d" + env "e"*t) ≤ √(env "b"^2 + env "c"^2) := Real.le_sqrt_of_sq_le cs
  have eq : env "a" = -√(env "b"^2 + env "c"^2) := by linarith
  exact h0 (by rw [eq]; linarith [r2, neg_sq (√(env "b"^2 + env "c"^2))])

theorem rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedForm_no_real_instance : rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedForm.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedForm_no_real_instance : rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedForm.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedForm_no_real_instance : rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedForm.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts_no_real_instance : rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts_no_real_instance : rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts_no_real_instance : rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "b" "c" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

end OSR.Rubi
