module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.11 #21: rewriting as the same integral. -/
theorem rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.conditions
      rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.body rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.result
      rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_real : rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_complex : rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule021XPowerTimesBinomialPowerTimesSinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.11 #22: rewriting as the same integral. -/
theorem rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.conditions
      rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.body rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.result
      rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_real : rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_complex : rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule022XPowerTimesBinomialPowerTimesCoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
