module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LiteralSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #180: rewriting as the same integral. -/
theorem rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule115TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_02_09Rule116TwoLinearPowersTimesPowerOfQuadraticBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi
