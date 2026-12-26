module

import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWeightedLinearFactorReductions
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWeightedReductionBinomialOrder
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWeightedReductionCombinedOrder
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWeightedTotalDegreeReductions

/-! # Weighted recurrences away from the printed denominator poles -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def coefficients : String → ℝ
  | "a" => 3
  | "a1" | "a2" | "c" => 2
  | "b2" => -1
  | "n" => 1 / 2
  | "non2" => 1 / 4
  | "m" | "p" | "q" | "d" => 0
  | _ => 1

private def DefinedSample (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients r.body

example : DefinedSample rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReductionDenominatorConditions,
    rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions,
    rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule065XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule066XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule067XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]
