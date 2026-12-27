module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.10: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts.conditions rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts.body rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts.result rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.var "m")))
    (V' := derivative% {rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts with
      result := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
    (T' := derivative% {rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one,
    IsDifferentiableTerm] at hF hN hz ⊢
  have d0 : P.powDefined (env "c" + (env "d" * x)) (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "c" + (env "d" * x)) (env "m" + -1) = P.pow (env "c" + (env "d" * x)) (env
      "m") * (env "c" + (env "d" * x))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts.heads rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts.heads], fun E _ => rubi04_03_10Rule016LinearPowerTimesPowerOfLinearInTanByParts_holds_of_laws (.complexWithHeads E) ⟩

theorem rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts.conditions rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts.body rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts.result
        rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.var "m")))
    (V' := derivative% {rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts with
      result := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2")))
    (T' := derivative% {rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_one,
    IsDifferentiableTerm] at hF hN hz ⊢
  have d0 : P.powDefined (env "c" + (env "d" * x)) (env "m") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "c" + (env "d" * x)) (env "m" + -1) = P.pow (env "c" + (env "d" * x)) (env
      "m") * (env "c" + (env "d" * x))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts.heads rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts.heads], fun E _ => rubi04_03_10UnreleasedRule027LinearPowerTimesPowerOfLinearInTanByParts_holds_of_laws (.complexWithHeads E) ⟩

end

end OSR.Rubi
