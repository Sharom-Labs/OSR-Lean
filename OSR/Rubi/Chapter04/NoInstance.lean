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
public import OSR.Rubi.Chapter04.Section04_03_01_01.ProofsRules006To011WithPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules011To015OfSecPowerAndPowerOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutConjugate
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutPowers
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutRoots
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules007To031AndVersion4_16Rule027
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedSubstitution
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules005To006OfPowerOfLinearInTanAndLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules005To052ByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules021To022OfSquareOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules025To027WithPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedNonzeroRadicandSplit
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedSubstitution
public import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules001To093OfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_04_01.StatedRules001To015
public import OSR.Rubi.Chapter04.Section04_03_10.ProofsRules005To026OfLinearPowerByReduction
public import OSR.Rubi.Chapter04.Section04_03_10.ProofsTangentRootByParts
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedOffCutConjugateRadicands
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules001To085
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
public import OSR.Rubi.Chapter04.Section04_07_07.ProofsRules001To018OfExpByReduction
public import OSR.Rubi.Chapter04.Section04_07_07.StatedReductionFormulas
public import OSR.Rubi.Chapter04.Section04_07_08.StatedAngleExponential
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
public import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules076To100
public import OSR.Toolkit.NoInstance
import OSR.Toolkit.NoInstanceVariant

@[expose] public section

/-! # Chapter 4: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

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

namespace OSR.Rubi

theorem rubi04_03_01_01Rule008PowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_01Rule008PowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_01_01Rule009PowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_01Rule009PowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution_no_real_instance : rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution_no_real_instance : rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution_no_real_instance : rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm_no_real_instance : rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution_no_real_instance : rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := conditionSumOfSquaresIsZero_iff.1 (hc (conditionSumOfSquaresIsZero "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h1, h2] at hv

theorem rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate_no_real_instance :
    rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule005SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule006SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm_no_real_instance : rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 7) rfl)

theorem rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitution_no_real_instance : rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule012SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 7) rfl)

theorem rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 8) rfl)

theorem rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewriting_no_real_instance : rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 9) rfl)

theorem rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule017SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 8) rfl)

theorem rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 7) rfl)

theorem rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule019SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 7) rfl)

theorem rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewriting_no_real_instance : rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitution_no_real_instance : rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewriting_no_real_instance : rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewriting_no_real_instance : rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule011SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction_no_real_instance : rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 30) rfl)

theorem rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_no_real_instance : rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts_no_real_instance : rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingAwayFromBranchCuts.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_no_real_instance : rubi04_03_01_02Rule022SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts_no_real_instance : rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingAwayFromBranchCuts.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution_no_real_instance : rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution_no_real_instance : rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "c" "d" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution_no_real_instance : rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "c" "d" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule021PowerOfLinearInTanTimesSquareOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution_no_real_instance : rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate_no_real_instance :
    rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionNondegenerate.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule030PowerOfLinearInTanOverLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule031PowerOfLinearInTanOverLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion_no_real_instance : rubi04_03_02_01Rule032OneOverTwoFactorsOfLinearInTanExpansion.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule033PowerOfLinearInTanOverLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule034TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule034TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion_no_real_instance : rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion_no_real_instance : rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule037TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule037TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule038PowerOfLinearInTanTimesSqrtOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule039TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule039TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction_no_real_instance : rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_02_01Rule042TwoPowersOfLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_02_01Rule042TwoPowersOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion_no_real_instance : rubi04_03_02_01Rule043PowerOfLinearInTanOverLinearInTanExpansion.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansion_no_real_instance : rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansion.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero_no_real_instance : rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution_no_real_instance : rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution_no_real_instance : rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction_no_real_instance : rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction_no_real_instance : rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_03_01Rule006TwoPowersOfLinearInTanTimesLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction_no_real_instance : rubi04_03_03_01Rule007TwoPowersOfLinearInTanTimesLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction_no_real_instance : rubi04_03_03_01Rule008TwoPowersOfLinearInTanTimesLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction_no_real_instance : rubi04_03_03_01Rule009TwoPowersOfLinearInTanTimesLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction_no_real_instance : rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_03_01Rule010TwoPowersOfLinearInTanTimesLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction_no_real_instance : rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReductionNondegenerate.NoRealInstance [] :=
  rubi04_03_03_01Rule011TwoPowersOfLinearInTanTimesLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (List.subset_append_left _ _)

theorem rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution_no_real_instance : rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion_no_real_instance : rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansion.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate_no_real_instance : rubi04_03_03_01Rule013PowerOfLinearInTanTimesLinearInTanOverLinearInTanExpansionNondegenerate.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion_no_real_instance : rubi04_03_03_01Rule015TwoPowersOfLinearInTanTimesLinearInTanExpansion.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant "a" "b" "c" "d" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 0) rfl)

theorem rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution_no_real_instance : rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "A" "B" (List.mem_of_getElem? (i := 5) rfl)
    (List.mem_of_getElem? (i := 9) rfl)

theorem rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution_no_real_instance : rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "A" "B" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 8) rfl)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction_no_real_instance : rubi04_03_04_01Rule005PowerOfLinearInTanTimesQuadraticInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "a" "b" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction_no_real_instance : rubi04_03_04_01Rule006PowerOfLinearInTanTimesQuadraticBinomialInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "a" "b" (List.mem_of_getElem? (i := 2) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction_no_real_instance : rubi04_03_04_02Rule008TwoPowersOfLinearInTanTimesQuadraticInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_no_real_instance : rubi04_03_04_02Rule009TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction_no_real_instance : rubi04_03_04_02Rule010TwoPowersOfLinearInTanTimesQuadraticInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_no_real_instance : rubi04_03_04_02Rule011TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction_no_real_instance : rubi04_03_04_02Rule012TwoPowersOfLinearInTanTimesQuadraticInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction_no_real_instance : rubi04_03_04_02Rule013TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 1) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_03_10Rule008LinearPowerOverLinearInTanReduction_no_real_instance : rubi04_03_10Rule008LinearPowerOverLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction_no_real_instance : rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := conditionSumOfSquaresIsZero_iff.1 (hc (conditionSumOfSquaresIsZero "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h1, h2] at hv

theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate_no_real_instance : rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := conditionSumOfSquaresIsZero_iff.1 (hc (conditionSumOfSquaresIsZero "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate, rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h1, h2] at hv

theorem rubi04_03_10Rule010LinearPowerOverLinearInTanReduction_no_real_instance : rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 4) rfl)

theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction_no_real_instance : rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := conditionSumOfSquaresIsZero_iff.1 (hc (conditionSumOfSquaresIsZero "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h1, h2] at hv

theorem rubi04_03_10Rule013LinearPowerOverLinearInTanReduction_no_real_instance : rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 3) rfl)

theorem rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting_no_real_instance : rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 6) rfl)

theorem rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting_no_real_instance : rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction_no_real_instance : rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts_no_real_instance :
    rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReductionByParts.NoRealInstance [] :=
  rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction_no_real_instance.of_conditions_subset rfl rfl (fun _ h => h)

theorem rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion_no_real_instance : rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := conditionSumOfSquaresIsZero_iff.1 (hc (conditionSumOfSquaresIsZero "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h1, h2] at hv

theorem rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts_no_real_instance : rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

theorem rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts_no_real_instance : rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 5) rfl)

end OSR.Rubi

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

namespace OSR.Rubi

theorem rubi04_07_07Rule005ExpTimesSinPowerClosedForm_no_real_instance : rubi04_07_07Rule005ExpTimesSinPowerClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hn
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have hn2 : env "n" + 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" + 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

theorem rubi04_07_07Rule006ExpTimesCosPowerClosedForm_no_real_instance : rubi04_07_07Rule006ExpTimesCosPowerClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hn
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have hn2 : env "n" + 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" + 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

theorem rubi04_07_07Rule015ExpTimesSecPowerClosedForm_no_real_instance : rubi04_07_07Rule015ExpTimesSecPowerClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hn
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have hn2 : env "n" - 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" - 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

theorem rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate_no_real_instance : rubi04_07_07Rule015ExpTimesSecPowerClosedFormNondegenerate.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hn
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have hn2 : env "n" - 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" - 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

theorem rubi04_07_07Rule016ExpTimesCscPowerClosedForm_no_real_instance : rubi04_07_07Rule016ExpTimesCscPowerClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hn
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have hn2 : env "n" - 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" - 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

theorem rubi04_07_07Rule016ExpTimesCscPowerClosedFormCorrected_no_real_instance : rubi04_07_07Rule016ExpTimesCscPowerClosedFormCorrected.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have hn := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hn
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hn
  have n_e := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have hn2 : env "n" - 2 ≠ 0 := fun h => hn (by linarith)
  have k : 0 < env "e"^2*(env "n" - 2)^2 := by positivity
  nlinarith [sq_nonneg (env "b"*env "c"*Real.log (env "F"))]

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_07_08Rule005PowerOfSinOfLinearInLogRewriting_no_real_instance : rubi04_07_08Rule005PowerOfSinOfLinearInLogRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hp
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hp
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_d
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_d
  have n_b := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_b
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_b
  have k : 0 < env "b"^2*env "d"^2*env "p"^2 := by positivity
  nlinarith [sq_nonneg (env "b")]

theorem rubi04_07_08Rule006PowerOfCosOfLinearInLogRewriting_no_real_instance : rubi04_07_08Rule006PowerOfCosOfLinearInLogRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hp
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hp
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_d
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_d
  have n_b := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_b
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_b
  have k : 0 < env "b"^2*env "d"^2*env "p"^2 := by positivity
  nlinarith [sq_nonneg (env "b")]

theorem rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewriting_no_real_instance : rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hp
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hp
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_d
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_d
  have n_b := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_b
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_b
  have k : 0 < env "b"^2*env "d"^2*env "p"^2 := by positivity
  nlinarith [sq_nonneg (env "m"+1)]

theorem rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewriting_no_real_instance : rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have hp := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hp
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hp
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_d := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_d
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_d
  have n_b := hc _ (List.mem_of_getElem? (i := 6) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_b
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_b
  have k : 0 < env "b"^2*env "d"^2*env "p"^2 := by positivity
  nlinarith [sq_nonneg (env "m"+1)]

theorem rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_no_real_instance : rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "b" * env "d" * env "p")]

theorem rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_no_real_instance : rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "b" * env "d" * env "p")]

theorem rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_no_real_instance : rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  have k : 0 < (env "m" + 1) ^ 2 := by positivity
  nlinarith [sq_nonneg (env "b" * env "d" * env "p")]

theorem rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_no_real_instance : rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  have k : 0 < (env "m" + 1) ^ 2 := by positivity
  nlinarith [sq_nonneg (env "b" * env "d" * env "p")]

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting_no_real_instance : rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 2) rfl)

theorem rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate_no_real_instance : rubi04_07_09Rule100FunctionTimesPowerOfLinearInCosOfFunctionAndSinOfFunctionRewritingNondegenerate.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting_no_real_instance : rubi04_07_05Rule077FunctionTimesPowerOfLinearInCosAndSinRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left "a" "b" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

end OSR.Rubi
