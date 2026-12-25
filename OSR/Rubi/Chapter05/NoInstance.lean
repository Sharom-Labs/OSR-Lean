module

public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules001To022
public import OSR.Rubi.Chapter05.Section05_03_06.ProofsRules007To013OfExpOfArctan
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Toolkit.NoInstance

@[expose] public section

/-! # Chapter 5: rules with no instance

One proof for each rule and domain of the chapter that `data/no-instance.tsv` lists. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

namespace OSR.Rubi

theorem rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction_no_real_instance : rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

theorem rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction_no_real_instance : rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_e := hc _ (List.mem_of_getElem? (i := 1) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  have k : 0 < env "c"^2*env "d"^2+env "e"^2 := by positivity
  linarith

end OSR.Rubi

namespace OSR.Rubi

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting_no_real_instance : rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_c := hc _ (List.mem_of_getElem? (i := 3) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_c
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_c
  have k : 0 < env "c"^2+env "a"^2*env "d"^2 := by positivity
  linarith

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate_no_real_instance : rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  have n_c := hc _ (List.mem_of_getElem? (i := 4) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_c
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_c
  have k : 0 < env "c"^2+env "a"^2*env "d"^2 := by positivity
  linarith

theorem rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting_no_real_instance : rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting.NoRealInstance [] := by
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
  have n_e := hc _ (List.mem_of_getElem? (i := 7) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at n_e
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at n_e
  simp only [rubi05_03_06Rule041FunctionTimesQuadraticPowerTimesExpOfArctanOfLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at hv
  have k : 0 < env "c" + env "d"*t + env "e"*t^2 := by
    by_contra hh
    have hh := not_lt.1 hh
    simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, hh, not_lt.2 hh, hp] at hv
  have b2 : 0 < env "b"^2 := by positivity
  have p2 : 0 < 1 + env "a"^2 := by positivity
  have e0 : env "e" ≤ 0 := by
    by_contra hh
    have hh := not_le.1 hh
    have c0 : 0 < env "c" := by
      by_contra h
      nlinarith [mul_pos hh p2, mul_nonneg b2.le (neg_nonneg.2 (not_lt.1 h))]
    have := mul_pos c0 (inv_pos.2 p2)
    rcases h3.2 with h | h | h <;> first | linarith | exact n_c h | exact p2.ne' h
  have : env "b"^2*(env "c" + env "d"*t + env "e"*t^2) = env "e"*((env "a" + env "b"*t)^2 + 1) := by linear_combination h2 + env "b"*t*h1
  nlinarith [mul_pos b2 k, mul_nonneg (neg_nonneg.2 e0) (show 0 ≤ (env "a" + env "b"*t)^2 + 1 by positivity)]

end OSR.Rubi

namespace OSR.Rubi

theorem rubi05_03_07Rule053ArctanOfLinearInTanhReduction_no_real_instance : rubi05_03_07Rule053ArctanOfLinearInTanhReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rubi05_03_07Rule054ArccotOfLinearInTanhReduction_no_real_instance : rubi05_03_07Rule054ArccotOfLinearInTanhReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rubi05_03_07Rule055ArctanOfLinearInCothReduction_no_real_instance : rubi05_03_07Rule055ArctanOfLinearInCothReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rubi05_03_07Rule056ArccotOfLinearInCothReduction_no_real_instance : rubi05_03_07Rule056ArccotOfLinearInCothReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction_no_real_instance : rubi05_03_07Rule061LinearPowerTimesArctanOfLinearInTanhReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction_no_real_instance : rubi05_03_07Rule062LinearPowerTimesArccotOfLinearInTanhReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction_no_real_instance : rubi05_03_07Rule063LinearPowerTimesArctanOfLinearInCothReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

theorem rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction_no_real_instance : rubi05_03_07Rule064LinearPowerTimesArccotOfLinearInCothReduction.NoRealInstance [] := by
  refine CalculusRule.noRealInstance_of_false_at_point fun E env hc t hv => ?_
  have h1 := hc _ (List.mem_of_getElem? (i := 2) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ↓evalWithPowers_pow_two_real, ↓evalWithPowers_pow_four_real, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_two_iff_real, ↓definedWithPowers_pow_four_iff_real, ↓definedWithPowers_pow_neg_one_iff] at h1
  simp [intValue?_eq_some_iff, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h1
  nlinarith [sq_nonneg (env "c"-env "d")]

end OSR.Rubi
