module

import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsCancellingABinomialDenominator
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsShiftingOneBinomialPower
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsShiftingTwoBinomialPowers

/-! # Recurrences on defined inputs outside the selection tests -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (m n p b : ℝ) : String → ℝ
  | "m" => m
  | "n" => n
  | "p" => p
  | "b" | "b1" | "b2" => b
  | _ => 1

example : RealSample (coefficients 1 0 0 1) rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_03_02Rule013XPowerTimesBinomialPowerReductionDenominatorConditions, rubi01_01_03_02Rule013XPowerTimesBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 1 (-2) 0 1) rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_02Rule014XPowerTimesTwoBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 1 2 0 1) rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_03_02Rule015XPowerTimesBinomialPowerReductionDenominatorConditions, rubi01_01_03_02Rule015XPowerTimesBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 1 2 0 0) rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_02Rule016XPowerTimesTwoBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 1 0 0 1) rubi01_01_03_02Rule091XPowerTimesBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_03_02Rule091XPowerTimesBinomialPowerReductionDenominatorConditions, rubi01_01_03_02Rule091XPowerTimesBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 1 2 0 1) rubi01_01_03_02Rule093XPowerTimesBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_03_02Rule093XPowerTimesBinomialPowerReductionDenominatorConditions, rubi01_01_03_02Rule093XPowerTimesBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 3 2 1 1) rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions, rubi01_01_03_02Rule100XPowerOverBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 1 2 1 1) rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions, rubi01_01_03_02Rule101XPowerOverBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]
