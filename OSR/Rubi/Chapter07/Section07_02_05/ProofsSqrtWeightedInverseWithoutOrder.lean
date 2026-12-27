module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.LogInversePowerOrder
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

/-! # Integration by parts with square-root weights and unrestricted orders. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The square-root weighting introduces no order test beyond `n + 1 ≠ 0`. -/
def rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder : CalculusRule := { rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction with
  id := "integration.rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder"
  conditions := [
    .eq (.app2 .add (.var "e1") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d1"))) (.int 0),
    .eq (.app2 .add (.var "e2") (.app2 .mul (.var "c") (.var "d2"))) (.int 0),
    .gt (.var "d1") (.int 0), .gt (.int 0) (.var "d2"),
    inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder.conditions rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder.body rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder.result rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder, rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "d2" = d2,
      env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, Hg1, Ho2, hOrder, H5, H6⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  obtain ⟨hp3, hp5⟩ := raised_inverse_power L H11
  have hWeight := L.shift (e := m + -1 * 1) (r := P.pow (f + g * x) m * (f + g * x)⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp)
  have hWeight' : P.pow (f + g * x) (m + -1) = P.pow (f + g * x) m * (f + g * x)⁻¹ := by
    simpa only [mul_one] using hWeight.2
  simp only [hp3.2, hp5, hWeight.2, hWeight']
  have hn2 : d2 ≠ 0 := neg_ne_zero.mp (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).1).2
  have hn3 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)) (hn2)
  have hn4 : n + 1 ≠ 0 := hOrder
  have hn5 : b * c * I.root (-1 * d1 * d2) 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * (n + 1) = b * c * I.root (-1 * d1 * d2) 2
        * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1) hn3)))
        (hn4)
  have hn6 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.2.1) H6 (by ring)
  refine ⟨⟨hWeight.1, H10, hp3.1⟩, ⟨⟨⟨⟨H7, H10, hp3.1⟩, (Eq.mp (congrArg (I.rootDefined · 2)
      (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1), hn5⟩, (Eq.mp (congrArg
      (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1), hn5⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arccosh hc H10 hn6 rfl, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg1 Ho2 (hc.root _ H10).2.1 (hc.root _ H10).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1) ((hc.root _ H10).2.2)))
              ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).1) hn6))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f + g * x) m
      * I.root (d2 + (-(c * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2)) / I.root (-1 * d1
      * d2) 2) hq3 ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f + g * x) m
      * I.root (d2 + (-(c * d2)) * x) 2 ^ 2)) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2
      * I.root (-1 + c * x) 2)) hs1 ?_
  have hs2 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c * x)) n * P.pow (f + g * x) m * d1 * (c
      * x + 1))) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c * x) 2)) hs2 ?_
  have hx1 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho2).2).1) hn3)
  have hx2 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1)
          ((hc.root _ H10).2.2))
  have hx3 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H10).1) hn6)
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn9 : n + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize P.pow (a + b * X1) n = X3 at *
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

theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_real : rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder.HoldsForAllExponents .real := rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_complex : rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

/-- The original source has a value at these orders `m = n = 0`. -/
theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder_instance :
    let env := Function.update (logInverseSampleEnv .arccosh) "m" 0
    AllConditionsHold .real .real env rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder.body := by
  norm_num [rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReductionWithoutOrder, rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, inversePowerOrderCondition, logInverseSampleEnv,
    logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Function.update]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

end OSR.Rubi
