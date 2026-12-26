module

public import OSR.Rubi.Chapter04.Section04_03_01_01.ProofsRules006To011WithPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules011To015OfSecPowerAndPowerOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutConjugate
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutPowers
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutRoots
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules007To031AndVersion4_16Rule027
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedSubstitution
public import OSR.Toolkit.NoInstance
import OSR.Toolkit.NoInstanceVariant

@[expose] public section

/-! # Section 4.3.1 (powers of a linear expression in the tangent): rules with no instance. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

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
