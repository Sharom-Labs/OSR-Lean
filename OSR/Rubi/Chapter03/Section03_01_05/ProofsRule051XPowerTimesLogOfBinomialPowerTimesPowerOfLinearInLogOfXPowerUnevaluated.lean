module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.5 #34: rewriting as the same integral. -/
theorem rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.conditions
      rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.body rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.result
      rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_05Rule051XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
