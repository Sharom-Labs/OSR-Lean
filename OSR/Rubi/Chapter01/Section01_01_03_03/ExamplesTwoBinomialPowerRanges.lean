module

import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsNormalizedBinomialWithSecondPower
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsQuadraticBinomialExpansionWithNonzeroSlope
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsTwoBinomialAffineSubstitution
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsTwoBinomialTotalDegreeShifts
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsTwoBinomialWeightedShifts

/-! # Defined points outside the original selection regions -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

example : RealSample (fun
    | "b" => 0
    | "p" => 1/4
    | "q" => 2
    | _ => 1) rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, rubi01_01_03_03Rule047TwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_03Rule047TwoBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "p" => 1/4
    | "q" => -1/2
    | _ => 1) rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, rubi01_01_03_03Rule048TwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_03Rule048TwoBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "p" => 1/4
    | "q" => 0
    | "d" => 2
    | _ => 1) rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, rubi01_01_03_03Rule049TwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_03Rule049TwoBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "n" | "q" => 0
    | "p" => 2
    | _ => 1) rubi01_01_03_03Rule051TwoBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, rubi01_01_03_03Rule051TwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_03Rule051TwoBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "n" => 0
    | "p" => -1
    | "q" => -2
    | _ => 1) rubi01_01_03_03Rule052TwoBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, rubi01_01_03_03Rule052TwoBinomialPowersReductionDenominatorConditions, rubi01_01_03_03Rule052TwoBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "p" => 1
    | _ => 1) rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope := by
  norm_num [RealSample, rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansionNonzeroSlope, rubi01_01_03_03Rule034QuadraticBinomialPowerOverQuadraticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "u0" | "b" => 0
    | _ => 1) rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitutionNonzeroSlope := by
  norm_num [RealSample, rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitutionNonzeroSlope, rubi01_01_03_03Rule068TwoPowersOfBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]

example : RealSample (fun
    | "a" => 2
    | "b" => 0
    | "p" => 1/2
    | _ => 1) rubi01_01_03_03Rule067TwoBinomialPowersRewritingConstantScale := by
  norm_num [RealSample, rubi01_01_03_03Rule067TwoBinomialPowersRewritingConstantScale, rubi01_01_03_03Rule067TwoBinomialPowersRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, PowerDerivativeLaws.real.pow_int]
