module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules007To088WithFunctionFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.ReciprocalPowerFactor
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WithoutHeads

@[expose] public section
noncomputable section

/-! # Linked quadratic recurrences for an inverse hyperbolic exponential -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem linked_quadratic_exp_data [CharZero 𝕜] (L : InterpretationLaws I P)
    (ic : InverseFunctionDerivativeLaws I) {a c d x p : 𝕜} (he : a ^ 2 * c + d = 0)
    (hP : P.powDefined (c + d * x ^ 2) p) (hv : I.fnDefined .arctanh (a * x)) :
    let B := c + d * x ^ 2
    c ≠ 0 ∧ 1 + -(a * x) ^ 2 ≠ 0 ∧ P.powDefined B (p + 1) ∧
    P.pow B (p + 1) = P.pow B p * B ∧ P.pow B (p + 1 + -1) = P.pow B p := by
  have hB : c + d * x ^ 2 = c * (1 + -(a * x) ^ 2) := by linear_combination x ^ 2 * he
  have hc : c ≠ 0 := fun h => L.pow.ne_zero _ _ hP (by rw [hB, h, zero_mul])
  have hShift := L.shift (e := p + 1) (r := P.pow (c + d * x ^ 2) p * (c + d * x ^ 2))
    1 1 hP rfl (by norm_num) (by simp only [zpow_one])
  refine ⟨hc, ?_, hShift.1, hShift.2, ?_⟩
  · simpa only [sub_eq_add_neg] using ic.arctanh_ne _ hv
  · congr 1
    ring

/-- Keep just the coefficient link and the divisors of the quadratic recurrence. -/
def rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors : CalculusRule :=
  { rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction with
    id := "integration.rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors"
    description := "Apply the linked quadratic recurrence without order or integer restrictions"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
      .ne (.var "a") (.int 0), .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0)] }

private theorem rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.conditions rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.body
        rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.result rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors, rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, hz, hD⟩ := hc
  obtain ⟨hb, hh⟩ := hF
  obtain ⟨hc, hS, hp, hP, hM⟩ := linked_quadratic_exp_data L ic hq hb hh
  simp only [hP, hM]
  refine ⟨⟨hp, hh⟩, ⟨⟨⟨⟨hp, hh⟩, mul_ne_zero (mul_ne_zero hz hc) hD⟩,
      mul_ne_zero hc hD⟩, fun _ => FunctionHasDerivativeAt.arctanh ic hh rfl⟩, ?_⟩
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) p = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : n ^ 2 + -1 * 4 * (p + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_real : rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.HoldsForAllExponents .real :=
    rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_complex : rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_of_laws InterpretationLaws.complex .complex

/-- Keep just the coefficient link and the divisors of the quadratic recurrence. -/
def rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors : CalculusRule :=
  { rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction with
    id := "integration.rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors"
    description := "Apply the linked quadratic recurrence without order or integer restrictions"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
      .ne (.var "d") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.conditions rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.body rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.result rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors, rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, hz, hD⟩ := hc
  obtain ⟨hb, hh⟩ := hF
  obtain ⟨hc, hS, hp, hP, hM⟩ := linked_quadratic_exp_data L ic hq hb hh
  simp only [hP, hM]
  have ha : a ≠ 0 := fun h => hz (by linear_combination hq - h * a * c)
  have hd := mul_ne_zero (mul_ne_zero (show (2 : 𝕜) ≠ 0 by norm_num) hz) hD
  refine ⟨⟨hb, hh⟩, ⟨⟨⟨⟨hp, hh⟩, hd⟩, hd⟩, fun _ => FunctionHasDerivativeAt.arctanh ic hh rfl⟩, ?_⟩
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) p = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_real : rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.HoldsForAllExponents .real := rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_complex : rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_of_laws InterpretationLaws.complex .complex

/-- Keep just the coefficient link and the divisors of the quadratic recurrence. -/
def rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors : CalculusRule :=
  { rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction with
    id := "integration.rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors"
    description := "Apply the linked quadratic recurrence without order or integer restrictions"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0),
      .ne (.var "a") (.int 0), .ne (.app2 .add (.pow (.var "n") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .add (.var "p") (.int 1)) (.int 2)))) (.int 0)] }

private theorem rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.conditions rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.body rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.result rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors, rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, hz, hD⟩ := hc
  obtain ⟨hb, hh⟩ := hF
  obtain ⟨hc, hS, hp, hP, hM⟩ := linked_quadratic_exp_data L ic hq hb hh
  have hd : d ≠ 0 := by
    rw [show d = -(a ^ 2 * c) by linear_combination hq]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ hz) hc)
  simp only [hP, hM]
  refine ⟨⟨hp, hh⟩, ⟨⟨⟨⟨hp, hh⟩, mul_ne_zero (mul_ne_zero hz hd) hD⟩,
      mul_ne_zero hd hD⟩, fun _ => FunctionHasDerivativeAt.arctanh ic hh rfl⟩, ?_⟩
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) p = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : n ^ 2 + -1 * 4 * (p + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_real : rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.HoldsForAllExponents .real := rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_complex : rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReductionWithNonzeroReductionDivisors_holds_of_laws InterpretationLaws.complex .complex

/-- Pull out the reciprocal scale without linking it to the inverse hyperbolic argument. -/
def rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale : CalculusRule :=
  { rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale"
    description := "Factor the reciprocal weight independently at integral exponent"
    conditions := [.int (.var "p"), .ne (.var "d") (.int 0)] }

private theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale.conditions rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale.body rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale.result rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale, rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Bool.and_false,
    Bool.false_eq_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨⟨k, rfl⟩, hd⟩ := hc
  obtain ⟨⟨hx, h⟩, hA⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := InterpretationLaws.pow_add_mul_inv_eq_mul L k hx hd (L.pow.ne_zero _ _ h)
  exact ⟨⟨⟨⟨hd, h2⟩, hA⟩, h1⟩, h3,
    by linear_combination (u * I.exp (n * I.fn .arctanh (a * x))) * h4⟩

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale_holds_real : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale.HoldsForAllExponents .real := rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale_holds_of_laws InterpretationLaws.real

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale_holds_off_all_cuts : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale.HoldsOffAllCuts .complex := rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale_holds_complex : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale_holds_off_all_cuts

/-- The same normalization permits any defined function in the weight. -/
def rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScaleFunctionFactor : CalculusRule :=
  { rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingFunctionFactor with
    id := "integration.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScaleFunctionFactor"
    description := "Normalize the weight while retaining the arbitrary function factor"
    conditions := rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale.conditions }

def rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScaleFunctionFactor.heads : List HeadSemantics := []

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScaleFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScaleFunctionFactor.heads rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScaleFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale_holds_real.off_all_cuts_real)

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScaleFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScaleFunctionFactor.heads rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScaleFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingWithIndependentReciprocalScale_holds_off_all_cuts)

/-- Factor the proportional quadratic without imposing an integrality test on the exponential. -/
def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic : CalculusRule :=
  { rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting with
    id := "integration.rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic"
    description := "Split the proportional quadratic into principal affine powers"
    conditions := [.eq (.var "d") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.var "b")) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int (-1))))),
      .eq (.var "e") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int (-1))))),
      .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.int (-1)))) (.int 0))] }

private theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic_holds_of_laws {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic.conditions rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic.body rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic.result rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, Bool.and_false,
    Bool.false_eq_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, IsEmpty.forall_iff, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "p" = p, env "n" = n, env "u" = u at *
  simp only [neg_one_mul, Bool.false_and, Bool.false_eq_true, false_and, false_or, OfNat.ofNat_ne_zero,
    not_false_eq_true, true_and] at hc ⊢
  obtain ⟨⟨hD, hd⟩, ⟨_, he⟩, hs⟩ := hc
  have hs' : (∃ k : ℤ, p = k) ∨ I.lt 0 (c * (1 + -a ^ 2)⁻¹) := hs.imp_right And.right
  obtain ⟨hP, hA⟩ := hF
  have hQ : c + d * x + e * x ^ 2 = c * (1 + -a ^ 2)⁻¹ * (1 + -(a + b * x) ^ 2) := by
    rw [hd, he]
    field_simp
    ring
  have h0 : c * (1 + -a ^ 2)⁻¹ ≠ 0 := fun h => L.pow.ne_zero _ _ hP (by rw [hQ, h, zero_mul])
  obtain ⟨hC, _, hScale⟩ := L.toInterpretationLaws.pow_const_mul_eq_mul_pow J hs' h0 hQ hP
  obtain ⟨C, E⟩ := conjugatePowers_arctanh L J hA
  have hShift := C.pow_product_mul_quotient_eq_pow_mul_pow L.toInterpretationLaws
    (p := p) (k := n * 2⁻¹) (r := p + n * 2⁻¹) (s := p + -n * 2⁻¹) rfl (by ring)
  rw [show 1 + -a + -b * x = 1 + -(a + b * x) by ring,
      show 1 + a + b * x = 1 + (a + b * x) by ring]
  refine ⟨⟨C.right _, C.left _⟩, ⟨hD, hC⟩, ?_⟩
  rw [hScale, E]
  linear_combination -u * P.pow (c * (1 + -a ^ 2)⁻¹) p * hShift

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic_holds_real : rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic.HoldsForAllExponents .real :=
  rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic_holds_of_laws InverseFunctionLawsNearPoint.real PowerIdentities.real

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic_holds_off_all_cuts : rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic.HoldsOffAllCuts .complex :=
  rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic_holds_of_laws InverseFunctionLawsNearPoint.complex PowerIdentities.complex

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic_holds_complex : rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic_holds_off_all_cuts

/-- The same normalization permits any defined function in the weight. -/
def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadraticFunctionFactor : CalculusRule :=
  { rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingFunctionFactor with
    id := "integration.rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadraticFunctionFactor"
    description := "Normalize the weight while retaining the arbitrary function factor"
    conditions := rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic.conditions }

def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadraticFunctionFactor.heads : List HeadSemantics := []

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadraticFunctionFactor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadraticFunctionFactor.heads rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadraticFunctionFactor .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_real_of_holds_f (by decide) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic_holds_real.off_all_cuts_real)

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadraticFunctionFactor_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadraticFunctionFactor.heads rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadraticFunctionFactor .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
      (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingWithProportionalQuadratic_holds_off_all_cuts)

end OSR.Rubi
