module

import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWeightedLowerMonomialOrder
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWeightedLowerOrderTotalDegree
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWeightedRaiseMonomialOrder

/-! # Weighted recurrences with nonintegral monomial orders -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def coefficients (e n : ℝ) : String → ℝ
  | "a" => 3
  | "c" => 2
  | "n" => n
  | "e" => e
  | "m" | "p" | "q" => 0
  | _ => 1

private def DefinedSample (e n : ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real (coefficients e n) c) ∧
    DefinedWithPowers .real .real (coefficients e n) r.body

example : DefinedSample 1 (1 / 3) rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReductionScaleConditions,
    rubi01_01_03_04Rule027XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample (-1) (1 / 2) rubi01_01_03_04Rule030XPowerTimesTwoBinomialPowersReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule030XPowerTimesTwoBinomialPowersReductionScaleConditions,
    rubi01_01_03_04Rule030XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]
  exact ⟨0, by norm_num⟩

example : DefinedSample 1 (1 / 3) rubi01_01_03_04Rule031XPowerTimesTwoBinomialPowersReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule031XPowerTimesTwoBinomialPowersReductionScaleConditions,
    rubi01_01_03_04Rule031XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample 1 (1 / 3) rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions,
    rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample 1 (1 / 3) rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions,
    rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample 1 (1 / 3) rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions,
    rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample 1 (1 / 3) rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions,
    rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample (-1) (1 / 2) rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions,
    rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]
  exact ⟨0, by norm_num⟩

example : DefinedSample 1 (1 / 3) rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions,
    rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]
