module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules032To079WithSinOrCosOfFunctionOrReciprocal
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_09.ProofsRules053To075ByRewriting -- shake: keep (proof discovery)

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.conditions rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.body rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.result rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting, linearCPlusDTimesX,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
  have e1 : a + b * I.sin (2 * c + 2 * d * x) * 2⁻¹ = a + b * I.sin (c + d * x) * I.cos
      (c + d * x) := by
    rw [show 2 * c + 2 * d * x = 2 * (c + d * x) by ring, L.fn.sin_two]; ring
  rw [e1]
  tauto

theorem rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_real : rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.HoldsForAllExponents .real := rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_complex : rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule070LinearPowerTimesPowerOfLinearInProductOfSinAndCosRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
