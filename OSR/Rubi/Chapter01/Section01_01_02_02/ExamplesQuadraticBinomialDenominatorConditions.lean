module

import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules004To006OfXPowerAndQuadraticBinomialPower
import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules007To011OfXPowerByReduction
import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules008To027OfXPowerAndQuadraticBinomialPowerByReduction
import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules011To017ByReduction
import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules018To024WithPowersOfXAndQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_01_02_02.ProofsRules026To037OfXPowerAndQuadraticBinomialPowerByReduction

/-! # Points admitted by the denominator conditions for the quadratic reductions -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def sampleEnv (m p : ℝ) : String → ℝ
  | "m" => m
  | "p" => p
  | "a" => 2
  | "b" => 3
  | _ => 1

private def RealSample (m p : ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real (sampleEnv m p) c) ∧
    DefinedWithPowers .real .real (sampleEnv m p) r.body

example : RealSample 0 (-1) rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 1 rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 1 rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 1 rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule007XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 (-1) rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 1 rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule024XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 (-1) rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 1 rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 1 rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 1 rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 1 rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 3 (-1) rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 1 (-1) rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 1 rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 0 (-1) rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (1 / 3) 1 rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients, rubi01_01_02_02Rule011XPowerOverFractionalPowerOfQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (-4 / 3) 1 rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReductionAnyCoefficients, rubi01_01_02_02Rule012XPowerOverFractionalPowerOfQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample 2 0 rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution := by
  norm_num [RealSample, sampleEnv, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩
