module

import OSR.Rubi.Chapter01.Section01_01_03_02.ProofsQuarticBinomialExponentShift

/-! # A defined quartic recurrence outside the original residue class -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def sample : String → ℝ
  | "a" => 0
  | "m" => 1/2
  | _ => 1

example : (∀ c ∈ rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions.conditions,
      ConditionHoldsWithPowers .real .real sample c) ∧
    DefinedWithPowers .real .real sample rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions.body := by
  norm_num [sample, rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReductionDenominatorConditions,
    rubi01_01_03_02Rule025XPowerOverFractionalPowerOfQuarticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
