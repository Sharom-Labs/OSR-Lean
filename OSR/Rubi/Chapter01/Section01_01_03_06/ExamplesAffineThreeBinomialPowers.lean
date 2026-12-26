module

import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsAffineThreeBinomialPowers

/-! # Affine substitutions outside RUBI's selection tests -/

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi

private def zeroCoefficients {𝕜 : Type} [NatCast 𝕜] (k : String) : 𝕜 :=
  if k = "m" then Nat.cast 0 else if k ∈ ["u0", "v1", "x"] then Nat.cast 2 else Nat.cast 1

private def proportional {𝕜 : Type} [NatCast 𝕜] (k : String) : 𝕜 :=
  if k = "m" ∨ k = "p" then Nat.cast 0 else Nat.cast 1

example : (∀ c ∈ rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.conditions,
    ConditionHoldsWithPowers .real .real zeroCoefficients c) ∧
    DefinedWithPowers .real .real zeroCoefficients rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.body := by
  norm_num [zeroCoefficients, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow, Real.rpow_zero, Real.rpow_one]

example : (∀ c ∈ rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.conditions,
    ConditionHoldsWithPowers .complex .complex zeroCoefficients c) ∧
    DefinedWithPowers .complex .complex zeroCoefficients rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.body := by
  norm_num [zeroCoefficients, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex,
    FieldInterpretation.complex, intValue?_eq_some_iff, Complex.one_cpow, Complex.cpow_zero, Complex.cpow_one]

example : (∀ c ∈ rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain.conditions,
    ConditionHoldsWithPowers .real .real proportional c) ∧
    DefinedWithPowers .real .real proportional rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain.body := by
  norm_num [proportional, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real,
    FieldInterpretation.real, intValue?_eq_some_iff, Real.one_rpow, Real.rpow_zero, Real.rpow_one]

example : (∀ c ∈ rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut.conditions,
    ConditionHoldsWithPowers .complex .complex proportional c) ∧
    DefinedWithPowers .complex .complex proportional rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut.body := by
  norm_num [proportional, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex,
    FieldInterpretation.complex, intValue?_eq_some_iff, Complex.one_cpow, Complex.cpow_zero, Complex.cpow_one]

private def onCut (k : String) : ℂ :=
  if k ∈ ["v0", "v1"] then -1 else if k ∈ ["a", "c", "e"] then 2
  else if k ∈ ["m", "x"] then 0 else 1

example : (∀ c ∈ rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain.conditions,
    ConditionHoldsWithPowers .complex .complex onCut c) ∧
    DefinedWithPowers .complex .complex onCut rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain.body := by
  norm_num [onCut, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex,
    FieldInterpretation.complex, intValue?_eq_some_iff, Complex.one_cpow, Complex.cpow_zero, Complex.cpow_one]
  exact Or.inr ⟨1, by norm_num⟩
