module

import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsAffineNonzeroSlope

/-! # The identity change of variable is allowed -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def coefficients (k : String) : ℝ := if k = "u0" then 0 else 1

example : (∀ c ∈ rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope.conditions,
    ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope.body := by
  norm_num [coefficients, rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitutionNonzeroSlope, rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_one]
