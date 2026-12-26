module

import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsAffineNonzeroSlope

/-! # The identity change of variable is allowed -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def coefficients (k : String) : ℝ := if k = "u0" then 0 else 1

example : (∀ c ∈ rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitutionNonzeroSlope.conditions,
    ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitutionNonzeroSlope.body := by
  norm_num [coefficients, rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitutionNonzeroSlope, rubi01_01_03_05Rule016ThreePowersOfBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]
