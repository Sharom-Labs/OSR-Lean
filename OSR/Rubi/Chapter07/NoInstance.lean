module

public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules002To017
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules007To031AndUnreleasedRules028To030
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules001To016
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules005To009
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules007To010
public import OSR.Rubi.Chapter07.Section07_03_04.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules023To092
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules128To149WithLogarithmsAndGeneralForms
public import OSR.Rubi.Chapter07.Section07_03_06.StatedConstantFactor
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules013To037OfExpOfArctanhTimesPowersOfQuadraticBinomial
public import OSR.Toolkit.NoInstance

@[expose] public section

/-! # Chapter 7: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi

theorem rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_no_real_instance : rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have n_e : env "e" ≠ 0 := by tauto
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

end OSR.Rubi

namespace OSR.Rubi

theorem rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_no_real_instance : rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have n_e : env "e" ≠ 0 := by tauto
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_no_real_instance : rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

end OSR.Rubi

namespace OSR.Rubi

theorem rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReduction_no_real_instance : rubi07_01_06Rule006PowerOfLinearInArcsinhOfQuadraticBinomialReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReduction_no_real_instance : rubi07_01_06Rule011PowerOfLinearInArcsinhOfQuadraticBinomialReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm_no_real_instance : rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_no_real_instance : rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm_no_real_instance : rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_no_real_instance : rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm_no_real_instance : rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate_no_real_instance : rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm_no_real_instance : rubi07_01_06Rule007OneOverLinearInArcsinhOfQuadraticBinomialClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

theorem rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm_no_real_instance : rubi07_01_06Rule010OneOverSquareOfLinearInArcsinhOfQuadraticBinomialClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c")]

end OSR.Rubi

namespace OSR.Rubi

theorem rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm_no_real_instance : rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  simp only [rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv_mem_Icc b0 b1.le b2.le
  have d1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have d2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  nlinarith

theorem rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_no_real_instance : rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  simp only [rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv_mem_Icc b0 b1.le b2.le
  have d1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have d2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  nlinarith

theorem rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_no_real_instance : rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  simp only [rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv_mem_Icc b0 b1.le b2.le
  have d1 : -1 < env "c"*t := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have d2 : env "c"*t < 1 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  nlinarith

theorem rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm_no_real_instance : rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  simp only [rubi07_03_04Rule024LinearInArccothOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv_mem_Icc b0 b1.le b2.le
  exact absurd (add_mul_sq_nonpos_of_one_le_sq (by linarith) h2.le b) (not_le.2 k)

theorem rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm_no_real_instance : rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  simp only [rubi07_03_04Rule092LinearInArccothOverProductOfXAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv_mem_Icc b0 b1.le b2.le
  exact absurd (add_mul_sq_nonpos_of_one_le_sq (by linarith) h2.le b) (not_le.2 k)

theorem rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01_no_real_instance : rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  simp only [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv_mem_Icc b0 b1.le b2.le
  exact absurd (add_mul_sq_nonpos_of_one_le_sq (by linarith) h2.le b) (not_le.2 k)

theorem rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01_no_real_instance : rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  simp only [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "d" + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Real.sqrt_eq_zero', hh, not_lt.2 hh] at hv
  have b0 : env "c"*t ≠ 0 := by
    intro hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, mul_eq_zero.1 hh] at hv
  have b1 : -1 < (env "c"*t)⁻¹ := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : (env "c"*t)⁻¹ < 1 := by
    by_contra hh
    rw [mul_inv, mul_comm] at hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : 1 ≤ (env "c"*t)^2 := one_le_sq_of_inv_mem_Icc b0 b1.le b2.le
  exact absurd (add_mul_sq_nonpos_of_one_le_sq (by linarith) h2.le b) (not_le.2 k)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting_no_real_instance : rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting.NoRealInstance [] := by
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
  simp only [rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "c" + env "d"*t := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  have c0 : env "c" ≤ 0 := h2.elim le_of_lt fun h => by linarith
  have : (env "d"*t)^2 ≤ (env "c")^2 := by
    have : (env "d"*t)^2 = env "c"^2*(env "a"*t)^2 := by linear_combination -t^2*h1
    rw [this]; nlinarith [mul_nonneg (sq_nonneg (env "c")) (sub_nonneg.2 b)]
  nlinarith

theorem rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting_no_real_instance : rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting.NoRealInstance [] := by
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
  simp only [rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (add_mul_sq_nonpos_of_sq_le_one (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting_no_real_instance : rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting.NoRealInstance [] := by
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
  simp only [rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (add_mul_sq_nonpos_of_sq_le_one (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_no_real_instance : rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.NoRealInstance [] := by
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
  simp only [rubi07_03_06Rule030XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (add_mul_sq_nonpos_of_sq_le_one (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting_no_real_instance : rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting.NoRealInstance [] := by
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
  simp only [rubi07_03_06Rule031XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "c" + env "d"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a"*t := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : env "a"*t < 1 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b : (env "a"*t)^2 ≤ 1 := by nlinarith
  exact absurd (add_mul_sq_nonpos_of_sq_le_one (by linarith) (h2.elim le_of_lt fun h => by linarith) b) (not_le.2 k)

theorem rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting_no_real_instance : rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have h2 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h2
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h2
  have hp := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hp
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hp
  have h3 := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h3
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h3
  have n_b := hc _ (List.mem_of_getElem? (i := 11) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_b
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_b
  have n_c := hc _ (List.mem_of_getElem? (i := 5) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_c
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_c
  simp only [rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "c" + env "d"*t + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have b1 : -1 < env "a" + env "b"*t := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b2 : env "a" + env "b"*t < 1 := by
    by_contra hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh] at hv
  have b0 : 0 < env "b"^2 := by positivity
  have q : (env "a" + env "b"*t)^2 < 1 := by nlinarith
  have eq : env "b"^2*(env "c" + env "d"*t + env "e"*t^2) = env "e"*((env "a" + env "b"*t)^2 - 1) := by linear_combination h2 + env "b"*t*h1
  have e0 : env "e" < 0 := by
    by_contra hh
    nlinarith [mul_pos b0 k, mul_nonneg (not_lt.1 hh) (sub_nonneg.2 q.le)]
  have h4 : env "c" * (1 + -env "a"^2)⁻¹ ≤ 0 := by
    rcases h3.2 with h | h | h <;> simp_all [le_of_lt]
  have h5 : 1 + -env "a"^2 ≠ 0 := h3.1
  have h6 : env "c" * (1 + -env "a"^2)⁻¹ = -env "e"/env "b"^2 := by
    field_simp
    linear_combination h2
  have : 0 < -env "e"/env "b"^2 := div_pos (by linarith) b0
  linarith

end OSR.Rubi
