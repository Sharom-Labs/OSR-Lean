module

import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRule004WithWeakerConditions

/-! # Instances of weakened quadratic power formulae -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def RealSample (env : String → ℝ) (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env r.body

private noncomputable def sample : String → ℝ
  | "a" => 2
  | "c" => 4
  | "d" => 2
  | "e" => 3
  | "g" => 3
  | "m" => 2
  | "p" => 1/4
  | "q" => -1/2
  | "r" => 1/2
  | _ => 1

example : RealSample sample rubi01_01_02_06Rule004XPowerTimesThreeQuadraticBinomialPowersSubstitutionRationalSubstitution := by
  norm_num [RealSample, sample, rubi01_01_02_06Rule004XPowerTimesThreeQuadraticBinomialPowersSubstitutionRationalSubstitution, rubi01_01_02_06Rule004XPowerTimesThreeQuadraticBinomialPowersSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩
