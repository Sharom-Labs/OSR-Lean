module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.conditions rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.body rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.result rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := variableM + 1) (r := P.pow (d + e * x) variableM * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := variableM + 1 + -1) (r := P.pow (d + e * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) - 1) * h)
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) + 1) * h)
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (variableM + 1) ≠ 0 := by
    rw [show e * (variableM + 1) = e * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n) ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = 1 + -(variableC * P.pow x n) ^ 2 by ring]
  generalize P.pow (d + e * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2) = X3 at *
  generalize eD1 : 1 + -(variableC * X2) ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_real : rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.HoldsForAllExponents .real := rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_complex : rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.conditions rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.body
        rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.result rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := variableM + 1) (r := P.pow (d + e * x) variableM * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := variableM + 1 + -1) (r := P.pow (d + e * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) - 1) * h)
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9)
      (by linear_combination (-(P.pow x n * variableC) + 1) * h)
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (variableM + 1) ≠ 0 := by
    rw [show e * (variableM + 1) = e * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, H8, H9⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n) ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = 1 + -(variableC * P.pow x n) ^ 2 by ring]
  generalize P.pow (d + e * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2) = X3 at *
  generalize eD1 : 1 + -(variableC * X2) ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_real : rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.HoldsForAllExponents .real :=
    rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_complex : rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_03Rule017LinearPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.conditions rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.body rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.result rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := variableM + 1) (r := P.pow (d + e * x) variableM * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := variableM + 1 + -1) (r := P.pow (d + e * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC - 1) * ((P.pow x n
        * variableC + 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC + 1) * ((P.pow x n
        * variableC - 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (variableM + 1) ≠ 0 := by
    rw [show e * (variableM + 1) = e * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H10 rfl⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n)⁻¹ ^ 2 = ((P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1)) / (P.pow x n ^ 2 * variableC ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn2)) (mul_ne_zero (pow_ne_zero _ (L.pow_ne H8))
        (pow_ne_zero _ H5))
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize P.pow (d + e * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2)⁻¹ = X3 at *
  generalize eD1 : 1 + -(variableC * X2)⁻¹ ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  generalize eD3 : 1 + -1 * variableC ^ 2 * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_real : rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.HoldsForAllExponents .real := rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_complex : rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.conditions rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.body
        rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.result rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := variableM + 1) (r := P.pow (d + e * x) variableM * (d + e
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := variableM + 1 + -1) (r := P.pow (d + e * x) variableM) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn1 : P.pow x n * variableC - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC - 1) * ((P.pow x n
        * variableC + 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn2 : P.pow x n * variableC + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H10) (by
    rw [show 1 - (variableC * P.pow x n)⁻¹ ^ 2 = (P.pow x n * variableC + 1) * ((P.pow x n
        * variableC - 1) / (P.pow x n ^ 2 * variableC ^ 2)) by (generalize P.pow x n = X2 at *; field_simp; ring),
        h, zero_mul])
  have hn3 : 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * P.pow x n ^ 2 = (-1) * (P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  have hn4 : variableM + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : e * (variableM + 1) ≠ 0 := by
    rw [show e * (variableM + 1) = e * (variableM + 1) by ring]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, hp5.1, hn3⟩, ⟨⟨⟨⟨hp1.1, ⟨H8, H9⟩, H10⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H10 rfl⟩, ?_⟩
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn6 : 1 + -(variableC * P.pow x n)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * P.pow x n)⁻¹ ^ 2 = ((P.pow x n * variableC - 1) * (P.pow x n
        * variableC + 1)) / (P.pow x n ^ 2 * variableC ^ 2) by (generalize P.pow x n = X2 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn1) (hn2)) (mul_ne_zero (pow_ne_zero _ (L.pow_ne H8))
        (pow_ne_zero _ H5))
  have hn7 : variableM + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize P.pow (d + e * x) variableM = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .arctanh (variableC * X2)⁻¹ = X3 at *
  generalize eD1 : 1 + -(variableC * X2)⁻¹ ^ 2 = D1 at *
  generalize eD2 : variableM + 1 = D2 at *
  generalize eD3 : 1 + -1 * variableC ^ 2 * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_real : rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.HoldsForAllExponents .real :=
    rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_complex : rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_03Rule018LinearPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
