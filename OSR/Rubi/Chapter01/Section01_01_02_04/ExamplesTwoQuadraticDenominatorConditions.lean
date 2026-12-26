module

import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules026To050OfXPowerAndQuadraticBinomialPowerByReduction
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules028To037OfXPower
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules038To041OfXPowerAndTwoQuadraticBinomialPowersByReduction
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules042To045OfXPowerAndTwoQuadraticBinomialPowersByReduction
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules046To051OfXPower
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules052To059WithPowersOfXAndQuadraticBinomial

/-! # Points admitted by the weakened quadratic recurrences -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def sampleEnv (a b c d e m p q : ℝ) : String → ℝ
  | "a" => a
  | "b" => b
  | "c" => c
  | "d" => d
  | "e" => e
  | "m" => m
  | "p" => p
  | "q" => q
  | _ => 1

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def point1 := sampleEnv 2 1 3 0 1 0 0 1
private noncomputable def point2 := sampleEnv 2 1 3 0 1 0 0 0
private noncomputable def point3 := sampleEnv 2 0 3 0 1 0 0 0
private noncomputable def point4 := sampleEnv 2 0 3 1 1 0 0 0
private noncomputable def point5 := sampleEnv 2 1 3 1 1 0 0 0
private noncomputable def point6 := sampleEnv 2 1 3 0 1 0 1 0
private noncomputable def point7 := sampleEnv 2 0 3 1 1 1 0 1

example : RealSample point1 rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point1, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point1 rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point1, rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions, rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point2 rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point2, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point2 rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point2, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point3 rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point3, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point2 rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point2, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule038XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point4 rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point4, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule039XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point4 rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point4, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule040XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point3 rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point3, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule041XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point3 rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point3, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule042XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point3 rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point3, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule043XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point3 rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point3, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point2 rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point2, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point2 rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point2, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point5 rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point5, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point3 rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point3, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule048XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point6 rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point6, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions, rubi01_01_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point7 rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point7, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions, rubi01_01_02_04Rule052XTimesQuadraticBinomialPowerOverQuadraticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point2 rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point2, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule057XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point3 rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point3, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule058XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point4 rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point4, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule059XPowerTimesTwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
