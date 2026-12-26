module

import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearMonomialQuadraticByArbitraryPowerRecurrences
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearMonomialQuadraticByEvenOddExpansion

/-! # Points outside the original branch-selection conditions -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (a b c d m n p : ℝ) : String → ℝ
  | "a" => a
  | "b" => b
  | "c" => c
  | "d" => d
  | "m" => m
  | "n" => n
  | "p" => p
  | _ => 1

example : RealSample (coefficients 0 1 3 0 0 0 (1 / 4)) rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 1 0 1 0 0 (1 / 4)) rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 3 1 0 0 (1 / 4)) rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 1 3 1 (1 / 4) 0 (1 / 4)) rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 3 1 0 0 (1 / 4)) rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 3 0 0 1 (1 / 4)) rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNonnegativeIntegerPower := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansionNonnegativeIntegerPower, rubi01_01_02_08Rule046XPowerTimesLinearPowerTimesQuadraticBinomialPowerExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
