module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRule013AndUnreleasedRule013
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Integration by parts with the written primitive; the selection tests are not used. -/
def rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection : CalculusRule := { rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByParts with
  id := "integration.rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection"
  conditions := [] }

noncomputable def rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads : List HeadSemantics := rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByParts.heads

theorem rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.conditions rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.body rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.result rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.var "m")))
    (V' := derivative% {rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection with
      result := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
    (T' := derivative% {rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection, rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1

theorem rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads, rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByParts.heads], fun E _ => rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_of_laws (.realWithHeads E) ⟩

theorem rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads, rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByParts.heads], fun E _ => rubi02_01Rule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_of_laws (.complexWithHeads E) ⟩

/-- Integration by parts with the written primitive; the selection tests are not used. -/
def rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection : CalculusRule := { rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByParts with
  id := "integration.rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection"
  conditions := [] }

noncomputable def rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads : List HeadSemantics := rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByParts.heads

theorem rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.conditions rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.body rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.result
        rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))
      (.var "m")))
    (V' := derivative% {rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection with
      result := (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2")))
    (T' := derivative% {rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF hN y z hz => ?_
  simp only [rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection, rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1

theorem rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads, rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByParts.heads], fun E _ => rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_of_laws (.realWithHeads E) ⟩

theorem rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection.heads, rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByParts.heads], fun E _ => rubi02_01UnreleasedRule013LinearPowerTimesPowerOfBinomialInExpByPartsWithoutSelection_holds_of_laws (.complexWithHeads E) ⟩

end
end OSR.Rubi
