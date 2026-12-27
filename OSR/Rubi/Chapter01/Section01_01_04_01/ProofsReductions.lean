module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_01.StatedRules001To015
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.1: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm.conditions rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm.body rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm.result rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨H1, hq1, H2, H3⟩ := hc
  obtain rfl : n = j * p + j + 1 := by linear_combination -hq1
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := (j * p + j + 1) + -1 * 1) (r := P.pow x (j * p + j + 1) * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := (j * p + j + 1) + -1) (r := P.pow x (j * p + j + 1) * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := (j * p + j + 1) + -1 * 1 + -1) (r := P.pow x (j * p + j + 1) * (x ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hp5 := L.shift (v := a * P.pow x j + b * P.pow x (j * p + j + 1)) (e := p + 1) (r := P.pow (a * P.pow x j + b * P.pow x (j * p + j + 1)) p * (a * P.pow x j + b * P.pow x (j * p + j + 1))) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x (j * p + j + 1)) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * P.pow x (j * p + j + 1)) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, hp6.2, and_true]
  have hn1 : j * p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn2 : b * ((j * p + j + 1) + -1 * j) * (p + 1) * (P.pow x (j * p + j + 1) * x⁻¹) ≠ 0 := by
    rw [show b * ((j * p + j + 1) + -1 * j) * (p + 1) * (P.pow x (j * p + j + 1) * x⁻¹) = (P.pow x (j * p + j + 1) * b * (p + 1) * (j * p + 1)) / (x) by (generalize P.pow x (j * p + j + 1) = X2 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.pow_ne H5)) (H2)) (H3)) (hn1)) ((L.pow.ne_zero _ _ H4))
  refine ⟨⟨⟨⟨H4, H5⟩, hp5.1⟩, hp1.1, hn2⟩, ?_⟩
  have hx2 : P.pow x (j * p + j + 1) ≠ 0 := (L.pow_ne H5)
  have hn3 : (j * p + j + 1) + -1 * j ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x j = X1 at *
  generalize P.pow x (j * p + j + 1) = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize eD1 : (j * p + j + 1) + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm_holds_real : rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm.HoldsForAllExponents .real := (rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm_holds_complex : rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_04_01Rule001PowerOfXPowerSumClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

theorem rubi01_01_04_01Rule010PowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_04_01Rule010PowerOfXPowerSumReduction.conditions rubi01_01_04_01Rule010PowerOfXPowerSumReduction.body rubi01_01_04_01Rule010PowerOfXPowerSumReduction.result rubi01_01_04_01Rule010PowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_04_01Rule010PowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_01Rule010PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := j + -1 * 1) (r := P.pow x j * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := j + -1) (r := P.pow x j * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := x) (e := j + -1 * 1 + -1) (r := P.pow x j * (x ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hp5 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * P.pow x n) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, hp6.2, and_true]
  have hn1 : j - n ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn2 : a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) * (P.pow x j * x⁻¹) = ((-1) * (j - n) * P.pow x j * a * (p + 1)) / (x) by (generalize P.pow x j = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) ((L.pow_ne H4))) (H2)) (H3)) ((L.pow.ne_zero _ _ H4))
  have hn3 : a * (n + -1 * j) * (p + 1) ≠ 0 := by
    rw [show a * (n + -1 * j) * (p + 1) = (-1) * (j - n) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)) (H3)
  refine ⟨⟨⟨⟨H4, H5⟩, hp5.1⟩, H4, (L.pow_ne H4)⟩, ⟨⟨⟨⟨H4, H5⟩, hp5.1⟩, hp1.1, hn2⟩, hn3⟩, ?_⟩
  have hx2 : P.pow x j ≠ 0 := (L.pow_ne H4)
  have hn4 : n + -1 * j ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow x j = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize eD1 : n + -1 * j = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_04_01Rule010PowerOfXPowerSumReduction_holds_real : rubi01_01_04_01Rule010PowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_01_04_01Rule010PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_04_01Rule010PowerOfXPowerSumReduction_holds_complex : rubi01_01_04_01Rule010PowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_04_01Rule010PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
