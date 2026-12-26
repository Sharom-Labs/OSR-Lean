module

import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsWeightedMonomialRatios

/-! # The scaled monomial quotient at an integral inner order -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private noncomputable def coefficients : String → ℝ
  | "g" | "n" => 2
  | "m" => 1 / 2
  | "b" | "p" => 0
  | _ => 1

private def DefinedSample (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real coefficients c) ∧
    DefinedWithPowers .real .real coefficients r.body

example : DefinedSample rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewritingMonomialRatio := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewritingMonomialRatio,
    rubi01_01_03_06Rule008XPowerTimesThreeBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, Real.one_rpow]

example : DefinedSample rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewritingMonomialRatio := by
  norm_num [DefinedSample, coefficients, rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewritingMonomialRatio,
    rubi01_01_03_06Rule025XPowerTimesThreeBinomialPowersRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff, Real.one_rpow]
