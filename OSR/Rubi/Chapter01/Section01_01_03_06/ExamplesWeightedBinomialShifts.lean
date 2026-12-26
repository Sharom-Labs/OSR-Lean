module

import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsWeightedBinomialIntegerShifts
import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsWeightedBinomialLoweredOrder
import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsWeightedBinomialRaisedOrder

/-! # Weighted three-binomial reductions at a fractional monomial order -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def coefficients : String → ℝ
  | "a" => 3
  | "c" | "e" => 2
  | "n" => -1 / 3
  | "m" | "p" | "q" => 0
  | _ => 1

private def DefinedSample (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients r.body

example : DefinedSample rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions,
    rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions,
    rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions,
    rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions,
    rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions,
    rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions,
    rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionScaleConditions,
    rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]
