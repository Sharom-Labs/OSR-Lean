module

import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsQuadraticSharingLinearRootOverLinearDenominator
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsQuadraticSharingLinearRootWithOppositePowers

/-! # Points admitted by the shared-root recurrences -/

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

example : RealSample (coefficients (-1 / 4) 1 1 2 (1 / 4) (-1 / 4) (-5 / 8)) rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 0 2 (1 / 4) (-1 / 4) (1 / 4)) rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 1 0 (1 / 4) (-1 / 4) (1 / 4)) rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule055XPowerTimesQuadraticBinomialPowerOverLinearReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 0 2 1 (-1 / 4) (1 / 4)) rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 0 2 (-1 / 4) (-1 / 4) (1 / 4)) rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients (-1 / 4) 1 1 2 0 (5 / 4) (-5 / 4)) rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients (-1 / 4) 1 1 2 (-5 / 4) (-1 / 4) (1 / 4)) rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
