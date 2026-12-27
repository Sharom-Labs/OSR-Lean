module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules005To030AndVersion4_16Rule008
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts.conditions rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts.body rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts.result rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var
      "x") (.var "n")))) (.var "p")))
    (V' := derivative% {rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
          (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_one,
    IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers] at hb hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * P.pow x (env "n"))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * P.pow x (env "n"))) (env "p" + -1) = P.pow (env "a" + (env
      "b" * P.pow x (env "n"))) (env "p") * (env "a" + (env "b" * P.pow x (env "n")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have d6 : P.powDefined x (env "n") := by tauto
  have n6 := L.pow.ne_zero _ _ d6
  have m6 := L.alg.ne_zero _ _ d6
  have t6 := L.pow.shift_defined _ _ (-1) d6
  have r6 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n6 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t6
  obtain ⟨-, ⟨k, hk⟩, -⟩ := hb
  have v0 : P.powDefined x (env "m") := by tauto
  have v1 : P.powDefined x (env "m" + env "n") := hk ▸ L.pow.shift_defined _ _ k v0
  have v2 : P.pow x (env "m" + env "n") = P.pow x (env "m") * P.pow x (env "n") := by
    rw [hk, L.pow.pow_add_int _ _ _ n6, L.pow.pow_int]
  have v3 : P.powDefined x (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 v0
  have v4 : P.pow x (env "m" + 1) = P.pow x (env "m") * x := by
    simpa using L.pow.pow_add_int x (env "m") 1 n6
  have v5 := L.alg.ne_zero _ _ v0
  have v6 := L.alg.ne_zero _ _ v3
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r6, v2, v4]; field_simp <;> ring1)

theorem rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts.heads rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E _ =>
      rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts_holds_of_laws (.realWithHeads E) ⟩

theorem rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts.heads rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E _ =>
      rubi01_01_03_08Rule009XPowerTimesPolynomialTimesBinomialPowerByParts_holds_of_laws (.complexWithHeads E) ⟩

end

end OSR.Rubi
