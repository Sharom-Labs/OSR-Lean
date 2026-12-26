module

import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsAffineSubstitutionWithPositiveSlope
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsIntegerRatiosForPowerSubstitutions
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsRealBinomialProducts
import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsResonantBinomialReductions

/-! # Defined inputs excluded by the original selection tests -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

example : RealSample (fun
    | "a1" => -1
    | "a2" => 1
    | "b1" => 2
    | "b2" => 2
    | "p" => 1/2
    | _ => 1) rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct := by
  norm_num [RealSample, rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct, rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (fun
    | "m" => 2
    | "n" => 3
    | _ => 1) rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio := by
  norm_num [RealSample, rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionIntegerRatio, rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (fun
    | "m" => 0
    | "n" => 2
    | _ => 1) rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio := by
  norm_num [RealSample, rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionIntegerRatio, rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (fun
    | "m" => 1/2
    | "n" => 2
    | "p" => -3/4
    | _ => 1) rubi01_01_03_02Rule087XPowerTimesBinomialPowerReductionResonantDenominator := by
  norm_num [RealSample, rubi01_01_03_02Rule087XPowerTimesBinomialPowerReductionResonantDenominator, rubi01_01_03_02Rule087XPowerTimesBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (fun
    | "m" => 2
    | "n" => 2
    | "p" => -3/4
    | "a1" => 3
    | "a2" => 3
    | "b2" => -1
    | _ => 1) rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReductionResonantDenominator := by
  norm_num [RealSample, rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReductionResonantDenominator, rubi01_01_03_02Rule088XPowerTimesTwoBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (fun
    | "m" => 1/2
    | "v0" => 0
    | "v1" => 2
    | "n" => 2
    | _ => 1) rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope := by
  norm_num [RealSample, rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitutionPositiveRealSlope, rubi01_01_03_02Rule113XPowerTimesPowerOfBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
