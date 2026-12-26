module

import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsCombiningRealBinomialPowers
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsFactoringAnIntegerBinomialPower
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsMonomialBinomialSubstitutions
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRaisingTheOuterBinomialExponent
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsReciprocalSubstitutionInNestedPowers

/-! # Defined binomial inputs outside the old guards -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (a b n p x : ℝ) : String → ℝ
  | "a" => a
  | "b" => b
  | "a1" => -1
  | "n" => n
  | "q" => n
  | "p" => p
  | "x" => x
  | _ => 1

private theorem three_halves_not_integer : ¬ ∃ k : ℤ, (3 / 2 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have he : (3 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
  have hh : (3 : ℤ) = 2 * k := by exact_mod_cast he
  omega

example : RealSample (coefficients 1 0 2 0 1) rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator, rubi01_01_03_01Rule041BinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, three_halves_not_integer, Real.rpow_neg_one]

example : RealSample (coefficients 1 1 2 (1 / 4) 2) rubi01_01_03_01Rule047TwoBinomialPowersRewritingDefinedRealProduct := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Rule047TwoBinomialPowersRewritingDefinedRealProduct, rubi01_01_03_01Rule047TwoBinomialPowersRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, three_halves_not_integer, Real.rpow_neg_one]

example : RealSample (coefficients 1 1 0 1 2) rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Rule056BinomialPowerSubstitutionDefinedInput, rubi01_01_03_01Rule056BinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, three_halves_not_integer, Real.rpow_neg_one]

example : RealSample (coefficients 1 1 0 1 2) rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitutionDefinedInput, rubi01_01_03_01Version4_16Rule052BinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, three_halves_not_integer, Real.rpow_neg_one]

example : RealSample (coefficients 1 1 (1 / 2) 2 2) rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Version4_16Rule005BinomialPowerRewritingIntegerOuterPower, rubi01_01_03_01Version4_16Rule005BinomialPowerRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, three_halves_not_integer, Real.rpow_neg_one]
  exact .inl (by positivity)

example : RealSample (coefficients 1 1 (-1) 1 (-2)) rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal, rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, three_halves_not_integer, Real.rpow_neg_one]
  exact ⟨-1, by norm_num⟩

example : RealSample (coefficients 1 1 (3 / 2) 1 2) rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionRealJacobian := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionRealJacobian, rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, three_halves_not_integer, Real.rpow_neg_one]
  exact .inl (by positivity)
