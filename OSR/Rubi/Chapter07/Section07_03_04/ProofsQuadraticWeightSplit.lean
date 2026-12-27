module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

/-! # Splitting one quadratic factor off an inverse-angle weight -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem split_quadratic_weight [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    {f x d e m q : 𝕜} (hM : P.powDefined (f * x) m) (hQ : P.powDefined (d + e * x ^ 2) q) (W : 𝕜) :
    P.pow (f * x) m * P.pow (d + e * x ^ 2) q * W =
      d * (P.pow (f * x) m * P.pow (d + e * x ^ 2) (q + -1) * W) +
        (e * (f ^ 2)⁻¹) * (P.pow (f * x) (m + 2) * P.pow (d + e * x ^ 2) (q + -1) * W) := by
  have hf := left_ne_zero_of_mul (K.ne_zero _ _ hM)
  have hq : P.pow (d + e * x ^ 2) q = P.pow (d + e * x ^ 2) (q + -1) * (d + e * x ^ 2) := by
    simpa only [sub_eq_add_neg] using K.pow_eq_sub_one_mul q (K.ne_zero _ _ hQ)
  rw [hq, K.pow_add_two _ (K.ne_zero _ _ hM)]
  field_simp

/-- Split off one quadratic factor without linking its coefficients to the angle. -/
def rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient : CalculusRule :=
  { rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion with
    id := "integration.rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient"
    conditions := []
    result := .app2 .add (.app2 .mul (.var "d") (.var "I1"))
      (.app2 .mul (.app2 .mul (.var "e") (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I2"))
    description := "Split off one degree-two factor without factoring the power" }

private theorem rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient.conditions rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient.body
      rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient.result rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient, rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, mul_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q,
    env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨hM, hQ⟩, hW⟩ := hF
  have hq := L.pow.defined_add_neg_one hQ
  have hm := L.pow.defined_add_two hM
  have hf := left_ne_zero_of_mul (L.pow.ne_zero _ _ hM)
  have hfd := L.pow.defined_two hf
  have hf2 := pow_ne_zero 2 hf
  have hfc := L.pow.defined_neg_one hf2
  refine ⟨by tauto, by tauto, ?_⟩
  exact (split_quadratic_weight L.pow hM hQ _).symm

theorem rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient_holds_real :
    rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient.HoldsForAllExponents .real :=
  rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient_holds_complex :
    rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionWithActualQuadraticCoefficient_holds_of_laws InterpretationLaws.complex

/-- Split off one quadratic factor without linking its coefficients to the angle. -/
def rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient : CalculusRule :=
  { rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion with
    id := "integration.rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient"
    conditions := []
    result := .app2 .add (.app2 .mul (.var "d") (.var "I1"))
      (.app2 .mul (.app2 .mul (.var "e") (.pow (.pow (.var "f") (.int 2)) (.int (-1)))) (.var "I2"))
    description := "Split off one degree-two factor without factoring the power" }

private theorem rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient.conditions rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient.body
      rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient.result rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient, rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, mul_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q,
    env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨hM, hQ⟩, hW⟩ := hF
  have hq := L.pow.defined_add_neg_one hQ
  have hm := L.pow.defined_add_two hM
  have hf := left_ne_zero_of_mul (L.pow.ne_zero _ _ hM)
  have hfd := L.pow.defined_two hf
  have hf2 := pow_ne_zero 2 hf
  have hfc := L.pow.defined_neg_one hf2
  refine ⟨by tauto, by tauto, ?_⟩
  exact (split_quadratic_weight L.pow hM hQ _).symm

theorem rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient_holds_real :
    rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient.HoldsForAllExponents .real :=
  rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient_holds_complex :
    rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule088XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansionWithActualQuadraticCoefficient_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
