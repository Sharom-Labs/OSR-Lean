module

import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRule021TwoQuadraticBinomialPowersRewriting
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules022To042OfTwoQuadraticBinomialPowersByReduction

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

private noncomputable def point1 := sampleEnv 2 0 3 1 1 1 (1/2) (1/4)
private noncomputable def point2 := sampleEnv 2 0 3 1 1 1 (5/4) 0
private noncomputable def point3 := sampleEnv 2 0 3 1 1 1 0 0
private noncomputable def point4 := sampleEnv 2 1 3 0 1 1 0 0
private noncomputable def point5 := sampleEnv 2 1 4 2 1 1 0 0
private noncomputable def point6 := sampleEnv 2 0 3 0 1 1 0 0

example : RealSample point1 rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents := by
  norm_num [RealSample, sampleEnv, point1, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewritingAnyExponents, rubi01_01_02_03Rule021TwoQuadraticBinomialPowersRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point2 rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point2, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point3 rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point3, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point4 rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point4, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point3 rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point3, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point5 rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point5, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample point6 rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions := by
  norm_num [RealSample, sampleEnv, point6, rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
