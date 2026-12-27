module

import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearPowersBesideQuadraticRootsByExpansion
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearPowersBesideQuadraticRootsByReduction

/-! # Points beyond the half-integer branch-selection tests -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (a b c d m n : ℝ) : String → ℝ
  | "a" => a
  | "b" => b
  | "c" => c
  | "d" => d
  | "m" => m
  | "n" => n
  | _ => 1

private theorem quarter_not_int : ¬ ∃ k : ℤ, (1 / 4 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have he : (1 : ℝ) = ((4 * k : ℤ) : ℝ) := by push_cast; linarith
  have h : (1 : ℤ) = 4 * k := by exact_mod_cast he
  omega

example : RealSample (coefficients 0 1 1 1 (1 / 4) (1 / 4)) rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule114LinearPowerTimesSqrtQuadraticBinomialOverXExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, quarter_not_int]

example : RealSample (coefficients 1 0 1 0 (1 / 4) 0) rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule115LinearPowerTimesSqrtQuadraticBinomialOverXExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, quarter_not_int]

example : RealSample (coefficients 0 1 1 1 (1 / 4) (1 / 4)) rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, quarter_not_int]

example : RealSample (coefficients 1 0 1 0 (1 / 4) 0) rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule122LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, quarter_not_int]

example : RealSample (coefficients 0 1 1 1 (1 / 4) (1 / 4)) rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule123LinearPowerOverProductOfXAndSqrtQuadraticBinomialExpansion,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, quarter_not_int]

example : RealSample (coefficients 1 0 1 0 (1 / 4) 0) rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut := by
  norm_num [RealSample, coefficients, rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, quarter_not_int]

/-- Integer input powers can exist where the newly introduced linear square root does not. -/
example : PowerExtension.real.powDefined (1 + 1 * (-2)) 0 ∧
    ¬ FieldInterpretation.real.rootDefined (1 + 1 * (-2)) 2 := by
  norm_num [PowerExtension.real, FieldInterpretation.real]
  exact ⟨0, by norm_num⟩
