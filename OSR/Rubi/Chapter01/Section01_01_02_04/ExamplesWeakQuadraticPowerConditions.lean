module

import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules026To050WithWeakerConditions
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules028To037WithWeakerConditions
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules054To064WithWeakerConditions

/-! # Instances of weakened quadratic power formulae -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficientSample : String → ℝ
  | "a" => -1
  | "b" => 4
  | "c" => 3
  | "d" => 1
  | "m" => 1/2
  | "p" => 3/4
  | _ => 1

private noncomputable def proportionalSample : String → ℝ
  | "a" => 2
  | "c" => 4
  | "d" => 2
  | "m" => 0
  | "p" => 1/2
  | _ => 1

private noncomputable def fractionalSample : String → ℝ
  | "a" => 2
  | "c" => 3
  | "d" => 0
  | "m" => 1/2
  | _ => 1

private noncomputable def substitutionSample : String → ℝ
  | "a" => 2
  | "c" => 4
  | "d" => 2
  | "e" => 3
  | "m" => 2
  | "p" => 1/4
  | "q" => -1/2
  | _ => 1

example : RealSample coefficientSample rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers := by
  norm_num [RealSample, coefficientSample, rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers, rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample coefficientSample rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers := by
  norm_num [RealSample, coefficientSample, rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers, rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample proportionalSample rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions := by
  norm_num [RealSample, proportionalSample, rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate, rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample substitutionSample rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution := by
  norm_num [RealSample, substitutionSample, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitutionRationalSubstitution, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩

example : RealSample fractionalSample rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions := by
  norm_num [RealSample, fractionalSample, rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions, rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample fractionalSample rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions := by
  norm_num [RealSample, fractionalSample, rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions, rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
