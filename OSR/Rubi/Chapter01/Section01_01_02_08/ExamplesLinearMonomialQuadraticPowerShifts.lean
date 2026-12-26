module

import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearMonomialQuadraticByShiftingMonomialPower
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearMonomialQuadraticByShiftingQuadraticPower

/-! # Points admitted after dropping recurrence-selection tests -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (b c m p : ℝ) : String → ℝ
  | "a" => 2
  | "b" => b
  | "c" => c
  | "m" => m
  | "p" => p
  | _ => 1

example : RealSample (coefficients 1 0 (1 / 2) 0) rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 1 3 (-7 / 2) (1 / 4)) rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions, rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 1 3 0 (-1 / 4)) rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions, rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 1 3 0 (-1 / 4)) rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 3 0 0) rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 1 3 (1 / 2) 0) rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansionAnyExponents, rubi01_01_02_08Rule027XPowerTimesLinearTimesQuadraticBinomialPowerExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 1 3 (-3) 0) rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
