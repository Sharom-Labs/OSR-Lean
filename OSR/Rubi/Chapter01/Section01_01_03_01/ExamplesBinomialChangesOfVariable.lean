module

import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRationalRootBinomialSubstitutions
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsReciprocalBinomialSubstitutions

/-! # Binomial substitutions outside the old selection tests -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def coefficients (n p x : ℝ) : String → ℝ
  | "n" => n
  | "q" => n
  | "p" => p
  | "x" => x
  | _ => 1

example : RealSample (coefficients 0 1 2) rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Rule036BinomialPowerSubstitutionDefinedInput, rubi01_01_03_01Rule036BinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 0 1 2) rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Rule050TwoBinomialPowersSubstitutionDefinedInput, rubi01_01_03_01Rule050TwoBinomialPowersSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 0 0 2) rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitutionDefinedInput, rubi01_01_03_01Version4_16Rule040BinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

example : RealSample (coefficients 2 1 (-2)) rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Rule037BinomialPowerSubstitutionRationalExponent, rubi01_01_03_01Rule037BinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]
  exact ⟨⟨2, by norm_num⟩, ⟨(2 : ℤ), by norm_num⟩⟩

example : RealSample (coefficients 2 1 (-2)) rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Rule051TwoBinomialPowersSubstitutionRationalExponent, rubi01_01_03_01Rule051TwoBinomialPowersSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]
  exact ⟨⟨4, by norm_num⟩, ⟨(2 : ℤ), by norm_num⟩⟩

example : RealSample (coefficients 2 1 (-2)) rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent := by
  norm_num [RealSample, coefficients, rubi01_01_03_01Rule057BinomialPowerSubstitutionRationalExponent, rubi01_01_03_01Rule057BinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]
  exact ⟨⟨2, by norm_num⟩, ⟨(2 : ℤ), by norm_num⟩⟩

example : RealSample (coefficients 2 1 (-2)) rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent := by
  norm_num [RealSample, coefficients, rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitutionRationalExponent, rubi01_01_03_01UnreleasedRule066BinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]
  exact ⟨⟨2, by norm_num⟩, ⟨(2 : ℤ), by norm_num⟩⟩
