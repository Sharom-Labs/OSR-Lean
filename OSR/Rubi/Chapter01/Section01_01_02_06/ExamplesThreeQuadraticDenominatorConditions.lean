module

import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsThreeQuadraticsByRaisingQuadraticPower
import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsThreeQuadraticsByShiftingLeadingPower

/-! # Points outside the original recurrence guards -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (a b d : ℝ) : String → ℝ
  | "a" => a
  | "b" => b
  | "d" => d
  | "c" => 3
  | "e" => 4
  | "g" => 2
  | "m" | "p" | "q" => 0
  | _ => 1

example : RealSample (coefficients 2 1 0) rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 0) rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 1) rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 0) rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 0) rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 1) rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2 0 0) rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
