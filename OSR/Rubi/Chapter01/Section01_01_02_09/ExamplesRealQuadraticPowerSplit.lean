module

import OSR.Rubi.Chapter01.Section01_01_02_09.ProofsRealQuadraticPowerSplit

/-! # Real quadratic factorizations outside the old sign guards -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (a m n p : ℝ) : String → ℝ
  | "a" => a
  | "c" => -1
  | "m" => m
  | "n" => n
  | "p" => p
  | "x" => 2
  | _ => 1

private theorem quarter_not_integer : ¬ ∃ j : ℤ, (1 / 4 : ℝ) = j := by
  rintro ⟨j, hj⟩
  have h : (1 : ℝ) = ((4 * j : ℤ) : ℝ) := by push_cast; linarith
  have h' : (1 : ℤ) = 4 * j := by exact_mod_cast h
  omega

example : RealSample (coefficients 1 (1 / 4) (1 / 4) 1)
    rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewritingDefinedRealProduct := by
  norm_num [RealSample, coefficients,
    rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewritingDefinedRealProduct,
    rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real]

example : RealSample (coefficients (-1) (1 / 4) 1 (1 / 4))
    rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingSplitRealQuadraticPower := by
  norm_num [RealSample, coefficients, quarter_not_integer, intValue?_eq_some_iff,
    rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingSplitRealQuadraticPower,
    rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real]

/-- With integral `m`, a negative input base can be admissible but the split power is not. -/
example : PowerExtension.real.powDefined (-3) 1 ∧ PowerExtension.real.powDefined 3 (1 / 4) ∧
    ¬ PowerExtension.real.powDefined (-3) (1 / 4) := by
  norm_num [PowerExtension.real, quarter_not_integer]
  exact ⟨1, by norm_num⟩
