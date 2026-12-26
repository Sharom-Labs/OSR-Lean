module

public import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules006To010OfTwoPowersOfLinearInTanAndLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_03_01.ProofsRules011To013OfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_04_01.StatedRules001To015
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
public import OSR.Rubi.Chapter04.Section04_03_10.ProofsRules009To014WithPowersOfLinearAndLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_10.ProofsTangentRootByParts
public import OSR.Toolkit.NoInstance
import OSR.Toolkit.NoInstanceVariant

@[expose] public section

/-! # Sections 4.3.3, 4.3.4, and 4.3.10 (tangent): rules with no instance. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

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
