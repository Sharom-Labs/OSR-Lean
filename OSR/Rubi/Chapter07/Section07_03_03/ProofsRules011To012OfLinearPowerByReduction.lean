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

theorem rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.conditions rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.body rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.result rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : (d + e * x) ^ (k2 + 1) = (d + e * x) ^ k2 * (d + e
      * x) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜) + 1) (r := (d + e * x) ^ k2 * (d + e
      * x)) (k2 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x) ^ k2) k2 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hz2 : (a + I.fn .arctanh (variableC * x) * b) ^ (k1 - 1) = (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)
      * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜) + -1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1
      * (a + I.fn .arctanh (variableC * x) * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz2])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC * x)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1 * (a + I.fn .arctanh (variableC * x)
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn3 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn4 : 1 + -1 * variableC ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * x ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn5 : (k2 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : e * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show e * ((k2 : 𝕜) + 1) = e * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H3) (hn5)
  refine ⟨⟨⟨H8, hp6.1⟩, hp3.1, hn4⟩, ⟨⟨⟨⟨hp3.1, H8, hp2.1⟩, hn6⟩, hn6⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H8 rfl⟩, ?_⟩
  have hn7 : a + I.fn .arctanh (variableC * x) * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn9 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  rw [show 1 + -1 * variableC ^ 2 * x ^ 2 = 1 + -(variableC * x) ^ 2 by ring]
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize (d + e * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_real : rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .real := rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_complex : rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.conditions rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.body rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.result rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  have hz1 : (d + e * x) ^ (k2 + 1) = (d + e * x) ^ k2 * (d + e
      * x) := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜) + 1) (r := (d + e * x) ^ k2 * (d + e
      * x)) (k2 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜) + 1 + -1) (r := (d + e
      * x) ^ k2) k2 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hz2 : (a + I.fn .arctanh (variableC * x)⁻¹ * b) ^ (k1 - 1) = (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1 * (a + I.fn .arctanh (variableC * x)⁻¹
      * b)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜) + -1) (r := (a + I.fn .arctanh (variableC * x)⁻¹ * b) ^ k1
      * (a + I.fn .arctanh (variableC * x)⁻¹ * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, hz2])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + I.fn .arctanh (variableC * x)⁻¹ * b) ^ k1 * (a + I.fn .arctanh (variableC * x)⁻¹
      * b)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : x ≠ 0 := fun h => H8 (by linear_combination variableC * h)
  have hn2 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn4 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn5 : 1 + -1 * variableC ^ 2 * x ^ 2 ≠ 0 := by
    rw [show 1 + -1 * variableC ^ 2 * x ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn4)
  have hn6 : (k2 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : e * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show e * ((k2 : 𝕜) + 1) = e * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H3) (hn6)
  refine ⟨⟨⟨⟨H8, H9⟩, hp6.1⟩, hp3.1, hn5⟩, ⟨⟨⟨⟨hp3.1, ⟨H8, H9⟩, hp2.1⟩, hn7⟩, hn7⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hn8 : a + I.fn .arctanh (variableC * x)⁻¹ * b ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn9 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn2) (hn4)) (mul_ne_zero (pow_ne_zero _ H6) (pow_ne_zero _ hn3))
  have hn10 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize (d + e * x) ^ k2 = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize eD1 : a + X1 * b = D1 at *
  generalize eD2 : 1 + -(variableC * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : (k2 : 𝕜) + 1 = D3 at *
  generalize eD4 : 1 + -1 * variableC ^ 2 * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_real : rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .real := rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_complex : rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
