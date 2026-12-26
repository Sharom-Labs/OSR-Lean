module

public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules015To028OfLinearPowerByExpansion
public import OSR.Toolkit.NoInstance

@[expose] public section

/-! # Chapter 6: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi

theorem rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting_no_real_instance : rubi06_07_07Rule025ExpTimesPowerOfLinearInSinhRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "f" "g" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting_no_real_instance : rubi06_07_07Rule028ExpTimesPowerOfLinearInSinhRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "f" "g" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

theorem rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting_no_real_instance : rubi06_07_07Rule031ExpTimesCoshPowerTimesPowerOfLinearInSinhRewriting.NoRealInstance [] :=
  CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right "f" "g" (List.mem_of_getElem? (i := 0) rfl)
    (List.mem_of_getElem? (i := 1) rfl)

end OSR.Rubi

namespace OSR.Rubi

theorem rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction_no_real_instance : rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := conditionSumOfSquaresIsZero_iff.1 (hc (conditionSumOfSquaresIsZero "a" "b") (List.mem_of_getElem? (i := 0) rfl))
  simp only [rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h1, h2] at hv

theorem rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion_no_real_instance : rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := conditionSumOfSquaresIsZero_iff.1 (hc (conditionSumOfSquaresIsZero "a" "b") (List.mem_of_getElem? (i := 2) rfl))
  simp only [rubi06_07_09Rule007LinearPowerTimesCoshPowerOverLinearInSinhExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h1, h2] at hv

theorem rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion_no_real_instance : rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  obtain ⟨h1, h2⟩ := conditionSumOfSquaresIsZero_iff.1 (hc (conditionSumOfSquaresIsZero "a" "b") (List.mem_of_getElem? (i := 2) rfl))
  simp only [rubi06_07_09Rule015LinearPowerTimesSechPowerOverLinearInSinhExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h1, h2] at hv

end OSR.Rubi
