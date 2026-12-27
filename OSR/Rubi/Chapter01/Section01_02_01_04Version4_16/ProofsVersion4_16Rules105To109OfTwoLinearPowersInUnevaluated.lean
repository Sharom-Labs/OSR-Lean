module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules094To109OfTwoPowersOfLinearAndQuadraticPower
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.4 #105: rewriting as the same integral. -/
theorem rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated.conditions
      rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated.body rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated.result
      rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule105TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.4 #106: rewriting as the same integral. -/
theorem rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule106TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.4 #108: rewriting as the same integral. -/
theorem rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated.conditions
      rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated.body rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated.result
      rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule108TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.4 #109: rewriting as the same integral. -/
theorem rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule109TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

end OSR.Rubi
