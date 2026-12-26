module

import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsAffineChangeOfVariableForTwoLinearFactors
import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsFactoringAnIntegerQuadraticPower
import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRationalRootOfLinearFactor

/-! # Defined inputs outside the original selection guards -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (a c g m n p u0 : ℝ) : String → ℝ
  | "a" => a
  | "c" => c
  | "g" => g
  | "m" => m
  | "n" => n
  | "p" => p
  | "u0" => u0
  | _ => 1

example : RealSample (coefficients 4 0 0 2 (1 / 4) 1 0)
    rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope := by
  norm_num [RealSample, coefficients,
    rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitutionRationalRootAndNonzeroSlope,
    rubi01_01_02_09Rule018TwoLinearPowersOverQuadraticBinomialSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩

example : RealSample (coefficients 0 1 1 (1 / 4) (1 / 4) 1 0)
    rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower := by
  norm_num [RealSample, coefficients,
    rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegerQuadraticPower,
    rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewritingAnyCoefficients,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

example : RealSample (coefficients 4 1 1 1 1 1 0)
    rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope := by
  norm_num [RealSample, coefficients,
    rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope,
    rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]

/-- The quadratic can have a square root where the real linear factors do not. -/
example : PowerExtension.real.powDefined ((-4 : ℝ) + (-3) ^ 2) (1 / 2) ∧
    ¬ PowerExtension.real.powDefined ((-3 : ℝ) - 2) (1 / 2) := by
  have h : ¬ ∃ k : ℤ, (1 / 2 : ℝ) = k := by
    rintro ⟨k, hk⟩
    have h' : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    have hh : (1 : ℤ) = 2 * k := by exact_mod_cast h'
    omega
  norm_num [PowerExtension.real, h]
