module

import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsLeadingPowerShiftWithDenominatorConditions
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsQuadraticPowerShiftWithDenominatorConditions

/-! # Defined instances outside the recurrence-selection tests -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (a b c d : ℝ) : String → ℝ
  | "a" => a
  | "b" => b
  | "c" => c
  | "d" => d
  | "n" | "p" => 0
  | _ => 1

example : RealSample (coefficients 2 0 0 1) rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule042LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 0 1) rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule043LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 1 0) rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule044LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 1 1 0) rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule045LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 0 1) rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule046LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 1 0) rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule047LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 0 1) rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerateDenominatorConditions, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule048LinearPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
