module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.6 #4: rewriting as the same integral. -/
theorem rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.conditions
      rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.body rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.result
      rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_real : rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_complex : rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
