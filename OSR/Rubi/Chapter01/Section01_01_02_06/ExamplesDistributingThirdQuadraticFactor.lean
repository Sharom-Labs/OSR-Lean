module

import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsDistributingThirdQuadraticFactor

/-! # Cases excluded by the original positive-integer test -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def coefficients (g : ℝ) : String → ℝ
  | "g" => g
  | "r" => 0
  | "e" => 2
  | _ => 1

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

example : RealSample (coefficients 3) rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent := by
  norm_num [RealSample, coefficients, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrectedAnyExponent, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionCorrected, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 2) rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions := by
  norm_num [RealSample, coefficients, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionDenominatorConditions, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansionNondegenerate, rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
