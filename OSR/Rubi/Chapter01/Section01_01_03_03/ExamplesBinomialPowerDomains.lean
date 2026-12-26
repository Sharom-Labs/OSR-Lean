module

import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsBinomialPowerReversals
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsCubicBinomialPartialFractions
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRationalExponentSubstitution
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsReciprocalBinomialWithoutIntegerPart
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsTwoBinomialAppellDomain

/-! # Defined points for the widened binomial rules -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def sampleInterp : FieldInterpretation ℝ :=
  FieldInterpretation.real.withHeadInterpretation { HeadInterpretation.none with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers sampleInterp (.realWithHeads _) env c) ∧
    DefinedWithPowers sampleInterp (.realWithHeads _) env r.body

example : RealSample (fun _ => 1) rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent := by
  norm_num [RealSample, rubi01_01_03_03Rule004TwoBinomialPowersSubstitutionRationalExponent, rubi01_01_03_03Rule004TwoBinomialPowersSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, sampleInterp,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]
  exact ⟨1, by norm_num⟩

example : RealSample (fun
    | "p" => 1/2
    | _ => 1) rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents := by
  norm_num [RealSample, rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents, rubi01_01_03_03Rule020TwoBinomialPowersRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, sampleInterp,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "a" => 3
    | "b" => 2
    | "c" => 4
    | _ => 1) rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant := by
  norm_num [RealSample, rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansionNonzeroDeterminant, rubi01_01_03_03Rule044OneOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, sampleInterp,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "b" | "d" => 0
    | "p" => 1/2
    | "q" => 1/4
    | _ => 1) rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain := by
  norm_num [RealSample, rubi01_01_03_03Rule066TwoBinomialPowersClosedFormAppellDomain, rubi01_01_03_03Rule066TwoBinomialPowersClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, sampleInterp,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]
  all_goals exact ⟨1, by norm_num⟩

example : RealSample (fun
    | "m" => 0
    | "q" => 0
    | "p" => 2
    | _ => 1) rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower := by
  norm_num [RealSample, rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower, rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, sampleInterp,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "a" | "d" => 2
    | "mn" | "x" => -1
    | _ => 1) rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingWithoutIntegerPart := by
  norm_num [RealSample, rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingWithoutIntegerPart, rubi01_01_03_03Version4_16Rule057TwoBinomialPowersRewritingCorrected,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, sampleInterp,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]
  exact ⟨⟨1, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩⟩
