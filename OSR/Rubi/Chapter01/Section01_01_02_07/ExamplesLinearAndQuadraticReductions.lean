module

import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsLinearNumeratorReductionWithWeakerConditions
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsSharedRootReductionWithWeakerConditions

/-! # Instances outside the original linear–quadratic reduction guards -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (a c d : ℝ) : String → ℝ
  | "a" => a
  | "c" => c
  | "d" => d
  | "m" | "n" | "p" => 0
  | "x" => 2
  | _ => 1

example : RealSample (coefficients 2 0 1) rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 1 0) rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions, rubi01_01_02_07Rule004LinearTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 0) rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 0) rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients (-1) 1 1) rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients (-1) 1 1) rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions, rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
