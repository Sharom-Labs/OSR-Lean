module

import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsScaledMonomialRatios

/-! # Scaling outside the integer-part rewrite's selection tests -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def sampleEnv : String → ℝ
  | "c" | "n" => 2
  | "m" => 1 / 2
  | _ => 1

private def RealSample (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real sampleEnv c) ∧
    DefinedWithPowers .real .real sampleEnv r.body

example : RealSample rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio := by
  norm_num [RealSample, sampleEnv, rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewritingMonomialRatio, rubi01_01_03_02Rule010XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio := by
  norm_num [RealSample, sampleEnv, rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewritingMonomialRatio, rubi01_01_03_02Rule011XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewritingMonomialRatio := by
  norm_num [RealSample, sampleEnv, rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewritingMonomialRatio, rubi01_01_03_02Rule081XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewritingMonomialRatio := by
  norm_num [RealSample, sampleEnv, rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewritingMonomialRatio, rubi01_01_03_02Rule082XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewritingMonomialRatio := by
  norm_num [RealSample, sampleEnv, rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewritingMonomialRatio, rubi01_01_03_02Rule085XPowerTimesBinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewritingMonomialRatio := by
  norm_num [RealSample, sampleEnv, rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewritingMonomialRatio, rubi01_01_03_02Rule086XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff]
