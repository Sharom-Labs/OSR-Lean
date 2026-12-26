module

import OSR.Rubi.Chapter01.Section01_02_01_09.ProofsAffineNonzeroSlope

/-! # The identity change of variable is allowed -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def coefficients (k : String) : ℝ := if k = "u0" then 0 else 1

example : (∀ c ∈ rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope.conditions,
    ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope.body := by
  norm_num [coefficients, rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope, rubi01_02_01_09Rule021TwoPowersOfQuadraticInLinearTimesQuadraticInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]

example : (∀ c ∈ rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope.conditions,
    ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope.body := by
  norm_num [coefficients, rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope, rubi01_02_01_09Rule022TwoPowersOfQuadraticInLinearTimesLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]

example : (∀ c ∈ rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope.conditions,
    ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope.body := by
  norm_num [coefficients, rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope, rubi01_02_01_09Rule023TwoPowersOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]

example : (∀ c ∈ rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope.conditions,
    ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope.body := by
  norm_num [coefficients, rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitutionNonzeroSlope, rubi01_02_01_09Rule024PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]

example : (∀ c ∈ rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope.conditions,
    ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope.body := by
  norm_num [coefficients, rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitutionNonzeroSlope, rubi01_02_01_09Rule025PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]

example : (∀ c ∈ rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope.conditions,
    ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope.body := by
  norm_num [coefficients, rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitutionNonzeroSlope, rubi01_02_01_09Rule026PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearTimesQuadraticBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]
