module

public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules005To006OfPowerOfLinearInTanAndLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules005To029WithPowersOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules021To022OfSquareOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules025To027WithPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules030To032OverLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules033To036WithPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules037To039WithPowersOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules040To041OfTwoPowersOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules042To045WithPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedNonzeroRadicandSplit
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedSubstitution
public import OSR.Toolkit.NoInstance
import OSR.Toolkit.NoInstanceVariant

@[expose] public section

/-! # Section 4.3.2 (two powers of linear expressions in the tangent): rules with no instance. -/

set_option linter.unusedSimpArgs false

open OSR OSR.Calculus OSR.FractionalPower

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
