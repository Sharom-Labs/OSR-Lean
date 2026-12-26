module

import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWeightedBinomialPowerShifts

/-! # Weighted reductions at a nonintegral monomial order -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def coefficients : String → ℝ
  | "a" => 3
  | "c" => 2
  | "n" => 1 / 2
  | "m" | "p" | "q" => 0
  | _ => 1

private def DefinedSample (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients r.body

example : DefinedSample rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule028XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule029XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule029XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule029XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_04Rule032XPowerTimesTwoBinomialPowersReductionDenominatorConditions := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_04Rule032XPowerTimesTwoBinomialPowersReductionDenominatorConditions,
    rubi01_01_03_04Rule032XPowerTimesTwoBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow]
