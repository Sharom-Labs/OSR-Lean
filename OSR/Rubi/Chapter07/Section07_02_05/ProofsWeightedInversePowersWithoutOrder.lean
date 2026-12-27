module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.LogInversePowerOrder
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

/-! # An affine power times an inverse-function power, without order bounds. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The exponents are unrestricted except for the denominator `n + 1`. -/
def rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder : CalculusRule := { rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction with
  id := "integration.rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder"
  conditions := [
    .eq (.app2 .add (.var "e1") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d1"))) (.int 0),
    .eq (.app2 .add (.var "e2") (.app2 .mul (.var "c") (.var "d2"))) (.int 0),
    .gt (.var "d1") (.int 0), .gt (.int 0) (.var "d2"),
    inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder.conditions rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder.body rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder.result rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder, rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d1" = d1, env "e1" = e1, env "d2" = d2, env "e2" = e2 at *
  obtain ⟨hq1, hq2, Hg2, Ho1, hOrder, H3, H4⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  obtain ⟨hp2, hp4⟩ := raised_inverse_power L H9
  have hWeight := L.pow.defined_add_neg_one H7
  have hShift := L.pow.pow_add_neg_one m (L.pow.ne_zero _ _ H7)
  have hShift' : P.pow (f + g * x) (m + -1 * 1) = P.pow (f + g * x) m * (f + g * x)⁻¹ := by
    simpa only [mul_one, div_eq_mul_inv] using hShift
  simp only [hp2.2, hp4, div_eq_mul_inv] at hShift ⊢
  simp only [hShift, hShift']
  have hn1 : d2 ≠ 0 := neg_ne_zero.mp (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).1).2
  have hn2 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg2).2)) (hn1)
  have hn3 : n + 1 ≠ 0 := hOrder
  have hn4 : b * c * I.root (-1 * d1 * d2) 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * (n + 1) = b * c * I.root (-1 * d1 * d2) 2
        * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1) hn2)))
        (hn3)
  have hn5 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨(by simpa only [mul_one] using hWeight), H8, hp2.1⟩, ⟨⟨⟨⟨H7, H8, hp2.1⟩, (Eq.mp (congrArg (I.rootDefined · 2)
      (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1), hn4⟩, (Eq.mp (congrArg
      (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1), hn4⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arccosh hc H8 hn5 rfl, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg2 Ho1 (hc.root _ H8).2.1 (hc.root _ H8).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H8).2.1) ((hc.root _ H8).2.2))) ((L.root_ne_zero
              (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H8).1) hn5))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f + g * x) m)) / (I.root (d2 + (-(c * d2)) * x) 2 * I.root (-1 * d1 * d2) 2 * I.root (d1 + (c
      * d1) * x) 2)) hq3 ?_
  have hn8 : c * x - 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn9 : d2 + (-(c * d2)) * x ≠ 0 := by
    rw [show d2 + (-(c * d2)) * x = (-1) * d2 * (c * x - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn8)
  have hx1 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne_zero H11 hn9)
  have hx2 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho1).2).1) hn2)
  have hn10 : c * x + 1 ≠ 0 := fun h => (hc.root _ H8).2.2 (by linear_combination h)
  have hn11 : d1 + (c * d1) * x ≠ 0 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring]
    exact mul_ne_zero ((L.root_of_pos _ Hg2).2) (hn10)
  have hx3 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne_zero H10 hn11)
  have hx4 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H8).2.1)
          ((hc.root _ H8).2.2))
  have hx5 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H8).1) hn5)
  have hx6 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn12 : n + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize P.pow (f + g * x) m = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.root (-1 + c * x) 2 = X6 at *
  generalize I.root (1 + c * x) 2 = X7 at *
  generalize I.root (-1 * d1 * d2) 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder_holds_real : rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder.HoldsForAllExponents .real := rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder_holds_complex : rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

/-- The original source is defined at this point with `m = 0` and `n = -2`. -/
theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder_instance :
    let env := Function.update (Function.update (logInverseSampleEnv .arccosh) "m" 0) "n" (-2)
    AllConditionsHold .real .real env rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder.body := by
  norm_num [rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReductionWithoutOrder, rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction, inversePowerOrderCondition, logInverseSampleEnv,
    logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Function.update]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

end OSR.Rubi
