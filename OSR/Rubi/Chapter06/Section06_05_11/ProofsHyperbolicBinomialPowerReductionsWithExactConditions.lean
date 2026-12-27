module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules001To018
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Hyperbolic power reduction by parts

The two powers of x in the source define the exponent difference by the
addition law, even when neither exponent is an integer. Shifting that
difference by one then provides both powers on the right-hand side.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions : CalculusRule := { rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction with
  id := "integration.rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:17"
  conditions := [.ne (.var "p") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions.conditions rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions.body rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions.result rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions.integrals := by
  refine L.reduction_holds (derivative% rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions, rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨H1, H3, H4⟩ := hc
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hp5 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * n) H6 H10 (by push_cast; ring)
  have hp2 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 1 (m + -1 * n + 1) H6 H10 (by push_cast; ring)
  have hp3 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * n + 1 + -1) H6 H10 (by push_cast; ring)
  have hp4 := L.pow_sub_one (p := n) (L.pow.ne_zero _ _ H10)
  simp only [hp2.2, hp3.2, hp4, hp5.2, zpow_one, zpow_neg_one, zpow_zero, mul_one, zpow_ofNat]
  have hp6 := L.shift (v := I.fn .sech (a + b * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .sech (a + b * P.pow x n)) p * (I.fn .sech (a + b
      * P.pow x n))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := I.fn .sech (a + b * P.pow x n)) (e := p + -1 + -1) (r := P.pow (I.fn .sech (a + b * P.pow x n)) p * (I.fn .sech (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2, hp7.2]
  have hn1 : b * n * (p + -1) ≠ 0 := by
    rw [show b * n * (p + -1) = (p - 1) * b * n by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) (H3)) (H4)
  refine ⟨⟨hp5.1, ⟨H10, H8⟩, hp6.1⟩, ⟨⟨⟨⟨hp2.1, ⟨H10, H8⟩, hp6.1⟩, hn1⟩, hn1⟩,
      fun _ => FunctionHasDerivativeAt.sech L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .sech (a + b * P.pow x n)) p * P.pow x m) / I.fn .sech (a + b
      * P.pow x n)) (tanh_eq_sinh_mul_sech L.fn (a + b * P.pow x n)) ?_
  have hx1 : P.pow x n ≠ 0 := L.alg.ne_zero _ _ H10
  have hx2 : I.fn .sech (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : p + -1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .sech (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .sinh (a + b * X2) = X5 at *
  generalize I.fn .tanh (a + b * X2) = X6 at *
  generalize eD1 : p + -1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions_holds_real : rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions.HoldsForAllExponents .real := rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions_holds_of_laws InterpretationLaws.real

theorem rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions_holds_complex : rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_05_11Rule017XPowerTimesPowerOfSechOfBinomialTimesSinhOfBinomialReductionWithExactConditions_holds_of_laws InterpretationLaws.complex

def rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions : CalculusRule := { rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction with
  id := "integration.rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.5 Hyperbolic secant/6.5.11 (e x)^m (a+b sech(c+d x^n))^p:18"
  conditions := [.ne (.var "p") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)] }

theorem rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions.conditions rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions.body rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions.result rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions.integrals := by
  refine L.reduction_holds (derivative% rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions, rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨H1, H3, H4⟩ := hc
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hp5 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * n) H6 H10 (by push_cast; ring)
  have hp2 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 1 (m + -1 * n + 1) H6 H10 (by push_cast; ring)
  have hp3 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * n + 1 + -1) H6 H10 (by push_cast; ring)
  have hp4 := L.pow_sub_one (p := n) (L.pow.ne_zero _ _ H10)
  simp only [hp2.2, hp3.2, hp4, hp5.2, zpow_one, zpow_neg_one, zpow_zero, mul_one, zpow_ofNat]
  have hp6 := L.shift (v := I.fn .csch (a + b * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .csch (a + b * P.pow x n)) p * (I.fn .csch (a + b
      * P.pow x n))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := I.fn .csch (a + b * P.pow x n)) (e := p + -1 + -1) (r := P.pow (I.fn .csch (a + b * P.pow x n)) p * (I.fn .csch (a + b
      * P.pow x n) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2, hp7.2]
  have hn1 : b * n * (p + -1) ≠ 0 := by
    rw [show b * n * (p + -1) = (p - 1) * b * n by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) (H3)) (H4)
  refine ⟨⟨hp5.1, ⟨H10, H8⟩, hp6.1⟩, ⟨⟨⟨⟨hp2.1, ⟨H10, H8⟩, hp6.1⟩, hn1⟩, hn1⟩,
      fun _ => FunctionHasDerivativeAt.csch L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .csch (a + b * P.pow x n)) p * P.pow x m) / I.fn .csch (a + b
      * P.pow x n)) (coth_eq_cosh_mul_csch L.fn (a + b * P.pow x n)) ?_
  have hx1 : P.pow x n ≠ 0 := L.alg.ne_zero _ _ H10
  have hx2 : I.fn .csch (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : p + -1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .csch (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .cosh (a + b * X2) = X5 at *
  generalize I.fn .coth (a + b * X2) = X6 at *
  generalize eD1 : p + -1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions_holds_real : rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions.HoldsForAllExponents .real := rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions_holds_of_laws InterpretationLaws.real

theorem rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions_holds_complex : rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_05_11Rule018XPowerTimesPowerOfCschOfBinomialTimesCoshOfBinomialReductionWithExactConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
