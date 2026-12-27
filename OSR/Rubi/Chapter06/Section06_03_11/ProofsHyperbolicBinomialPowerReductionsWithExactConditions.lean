module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_03_11.StatedRules001To020
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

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

def rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions : CalculusRule := { rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction with
  id := "integration.rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:19"
  conditions := [.eq (.var "q") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

theorem rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions.conditions rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions.body rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions.result rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions.integrals := by
  refine L.reduction_holds (derivative% rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions, rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨rfl, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, ⟨H6, H7⟩, H8⟩, ⟨H9, -⟩, H10⟩ := hF
  have hp5 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * n) H5 H9 (by push_cast; ring)
  have hp2 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 1 (m + -1 * n + 1) H5 H9 (by push_cast; ring)
  have hp3 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * n + 1 + -1) H5 H9 (by push_cast; ring)
  have hp4 := L.pow_sub_one (p := n) (L.pow.ne_zero _ _ H9)
  simp only [hp2.2, hp3.2, hp4, hp5.2, zpow_one, zpow_neg_one, zpow_zero, mul_one, zpow_ofNat] at H7 H8 H10 ⊢
  have hp6 := L.shift (v := I.fn .sech (a + b
      * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .sech (a + b * P.pow x n)) p * (I.fn .sech (a + b
      * P.pow x n))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2]
  have hpq := L.pow_eq_of_zpow_eq (v := I.fn .tanh (a + b * P.pow x n)) (e := 1) (r := I.fn .tanh (a + b
      * P.pow x n)) 1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (zpow_one _)
  rw [hpq.2]
  refine ⟨⟨hp5.1, ⟨H9, H7⟩, H8⟩, ⟨⟨⟨⟨hp2.1, ⟨H9, H7⟩, H8⟩,
      mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩,
      fun _ => FunctionHasDerivativeAt.sech L.fn H7 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := L.alg.ne_zero _ _ H9
  have hx2 : I.fn .sech (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .sech (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .tanh (a + b * X2) = X5 at *
  field_simp
  ring

theorem rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions_holds_real : rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions.HoldsForAllExponents .real := rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions_holds_of_laws InterpretationLaws.real

theorem rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions_holds_complex : rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_03_11Rule019XPowerTimesPowerOfSechOfBinomialTimesTanhOfBinomialReductionWithExactConditions_holds_of_laws InterpretationLaws.complex

def rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions : CalculusRule := { rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction with
  id := "integration.rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions"
  legacyId := some "rubi:6 Hyperbolic functions/6.3 Hyperbolic tangent/6.3.11 (e x)^m (a+b tanh(c+d x^n))^p:20"
  conditions := [.eq (.var "q") (.int 1),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

theorem rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions.conditions rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions.body rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions.result rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions.integrals := by
  refine L.reduction_holds (derivative% rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions, rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨rfl, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, ⟨H6, H7⟩, H8⟩, ⟨H9, -⟩, H10⟩ := hF
  have hp5 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * n) H5 H9 (by push_cast; ring)
  have hp2 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 1 (m + -1 * n + 1) H5 H9 (by push_cast; ring)
  have hp3 := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * n + 1 + -1) H5 H9 (by push_cast; ring)
  have hp4 := L.pow_sub_one (p := n) (L.pow.ne_zero _ _ H9)
  simp only [hp2.2, hp3.2, hp4, hp5.2, zpow_one, zpow_neg_one, zpow_zero, mul_one, zpow_ofNat] at H7 H8 H10 ⊢
  have hp6 := L.shift (v := I.fn .csch (a + b
      * P.pow x n)) (e := p + -1) (r := P.pow (I.fn .csch (a + b * P.pow x n)) p * (I.fn .csch (a + b
      * P.pow x n))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp6.2]
  have hpq := L.pow_eq_of_zpow_eq (v := I.fn .coth (a + b * P.pow x n)) (e := 1) (r := I.fn .coth (a + b
      * P.pow x n)) 1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (zpow_one _)
  rw [hpq.2]
  refine ⟨⟨hp5.1, ⟨H9, H7⟩, H8⟩, ⟨⟨⟨⟨hp2.1, ⟨H9, H7⟩, H8⟩,
      mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩, mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)⟩,
      fun _ => FunctionHasDerivativeAt.csch L.fn H7 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := L.alg.ne_zero _ _ H9
  have hx2 : I.fn .csch (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .csch (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.fn .coth (a + b * X2) = X5 at *
  field_simp
  ring

theorem rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions_holds_real : rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions.HoldsForAllExponents .real := rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions_holds_of_laws InterpretationLaws.real

theorem rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions_holds_complex : rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_03_11Rule020XPowerTimesPowerOfCschOfBinomialTimesCothOfBinomialReductionWithExactConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
