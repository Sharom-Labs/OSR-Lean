module

import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRule026WithWeakerConditions
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRule027WithWeakerConditions
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRule028WithWeakerConditions
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRules001To007WithWeakerConditions
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRules008To011WithWeakerConditions
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRules023To025WithWeakerConditions
import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsRules031To032WithWeakerConditions

/-! # Instances of weakened quadratic power formulae -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def sample : String → ℝ
  | "a" => 2
  | "c" => 3
  | "e" => 4
  | "p" => 0
  | "q" => 0
  | "r" => 0
  | _ => 1

example : RealSample sample rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansionDenominatorConditions, rubi01_01_02_05Rule004QuadraticBinomialOverTwoSqrtsOfQuadraticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample sample rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_05Rule006TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample sample rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_05Rule007TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample sample rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_05Rule008TwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample sample rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05NondegenerateDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05NondegenerateDenominatorConditions, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, rubi01_01_02_05Rule025TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample sample rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions, rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_05Rule026TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample sample rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05NondegenerateDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05NondegenerateDenominatorConditions, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample sample rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerateDenominatorConditions, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample sample rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansionNondegenerate, rubi01_01_02_05Rule031ThreeQuadraticBinomialPowersExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample sample rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions := by
  norm_num [RealSample, sample, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerateDenominatorConditions, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansionNondegenerate, rubi01_01_02_05Rule032ThreeQuadraticBinomialPowersExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
