module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules005To031
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.7 #16: rewriting as the same integral. -/
theorem rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated.conditions
      rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated.body rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated.result
      rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated_holds_real : rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated_holds_complex : rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_07Rule031SecPowerTimesPowerOfBinomialInSecUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
