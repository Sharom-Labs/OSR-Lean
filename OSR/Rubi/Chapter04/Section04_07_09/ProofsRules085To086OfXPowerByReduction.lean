module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction.conditions rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction.body rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction.result rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = a * c := by linear_combination -hq1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1) (r := P.pow (b * x) (2 + -1 * n) *
      (b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (a * x)) (e := n + -1 * 1) (r := P.pow (I.cos (a * x)) n * (I.cos
      (a * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1 + -1) (r := P.pow (b * x)
      (2 + -1 * n) * ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.cos (a * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.cos (a * x)) n *
      (I.cos (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 2) (r := P.pow (b * x) (2 + -1 * n) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.cos (a * x)) (e := n + -1 * 2) (r := P.pow (I.cos (a * x)) n * (I.cos
      (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.sin (a * x) * x + I.cos (a * x) ≠ 0 := fun h => H9 (by
      linear_combination (c ^ 2 * (a * I.sin (a * x) * x + I.cos (a * x))) * h)
  have hn2 : a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) ≠ 0 := by
    rw [show a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) = a ^ 2 * c ^ 2 *
        (a * I.sin (a * x) * x + I.cos (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.cos (a * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.cos (a * x) + (a * c) * x * I.sin (a * x) ≠ 0 := by
    rw [show c * I.cos (a * x) + (a * c) * x * I.sin (a * x) = c * (a * I.sin (a * x) * x + I.cos
        (a * x)) by ring]
    exact mul_ne_zero (H5) (hn1)
  generalize I.cos (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (2 + -1 * n) = X3 at *
  generalize I.sin (a * x) = X4 at *
  generalize eD1 : c * X1 + (a * c) * x * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction_holds_real : rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction.HoldsForAllExponents .real := rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction_holds_complex : rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy.conditions rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy.body
        rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy.result rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = a * c := by linear_combination -hq1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1) (r := P.pow (b * x) (2 + -1 * n) *
      (b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (a * x)) (e := n + -1 * 1) (r := P.pow (I.cos (a * x)) n * (I.cos
      (a * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1 + -1) (r := P.pow (b * x)
      (2 + -1 * n) * ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.cos (a * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.cos (a * x)) n *
      (I.cos (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 2) (r := P.pow (b * x) (2 + -1 * n) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.cos (a * x)) (e := n + -1 * 2) (r := P.pow (I.cos (a * x)) n * (I.cos
      (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.sin (a * x) * x + I.cos (a * x) ≠ 0 := fun h => H9 (by
      linear_combination (c ^ 2 * (a * I.sin (a * x) * x + I.cos (a * x))) * h)
  have hn2 : a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) ≠ 0 := by
    rw [show a * (a * c) * (c * I.cos (a * x) + (a * c) * x * I.sin (a * x)) = a ^ 2 * c ^ 2 *
        (a * I.sin (a * x) * x + I.cos (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.cos (a * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.cos (a * x) + (a * c) * x * I.sin (a * x) ≠ 0 := by
    rw [show c * I.cos (a * x) + (a * c) * x * I.sin (a * x) = c * (a * I.sin (a * x) * x + I.cos
        (a * x)) by ring]
    exact mul_ne_zero (H5) (hn1)
  generalize I.cos (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (2 + -1 * n) = X3 at *
  generalize I.sin (a * x) = X4 at *
  generalize eD1 : c * X1 + (a * c) * x * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy_holds_real : rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy.HoldsForAllExponents .real :=
    rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy_holds_complex : rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_07_09Rule085XPowerTimesCosPowerOverSquareOfSumOfCosAndXReductionListCopy_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction.conditions rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction.body rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction.result rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = -(a * c) := by linear_combination hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := b * x) (e := n + 2 + -1 * 1) (r := P.pow (b * x) (n + 2) * (b * x)⁻¹) 1
      (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.fn .csc (a * x)) (e := n + 1) (r := P.pow (I.fn .csc
      (a * x)) n * I.fn .csc (a * x)) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := n + 2 + -1 * 1 + -1) (r := P.pow (b * x) (n + 2) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.fn .csc (a * x)) (e := n + 1 + -1) (r := P.pow (I.fn .csc
      (a * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := n + 2 + -1 * 2) (r := P.pow (b * x) (n + 2) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.fn .csc (a * x)) (e := n + 2) (r := P.pow (I.fn .csc
      (a * x)) n * I.fn .csc (a * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.cos (a * x) * x - I.sin (a * x) ≠ 0 := fun h => H10 (by
      linear_combination (c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x))) * h)
  have hn2 : a * (-(a * c)) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x)) ≠ 0 := by
    rw [show a * (-(a * c)) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos
        (a * x)) = a ^ 2 * c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, H8, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (b * x) (n + 2) * P.pow (I.fn .csc (a * x)) n * I.fn .csc
      (a * x) * (n + 1))) / (a * x * c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x))))
      (L.fn.cot_csc (a * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (b * x) (n + 2) * P.pow (I.fn .csc (a * x)) n * I.fn .csc (a * x) *
      (a ^ 2 * x ^ 2 - a * I.cos (a * x) * I.fn .csc (a * x) * n * x - a * I.cos
      (a * x) * I.fn .csc (a * x) * x + I.fn .csc (a * x) * n * I.sin (a * x) + I.fn .csc
      (a * x) * I.sin (a * x))) / (a ^ 2 * c ^ 2 * x ^ 2 * (a * I.cos (a * x) * x - I.sin
      (a * x)) ^ 2)) (L.fn.sin_csc (a * x)) ?_
  have hx1 : I.fn .csc (a * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) ≠ 0 := by
    rw [show c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) = (-1) * c * (a * I.cos
        (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn5 : a * I.cos (a * x) * x - I.sin (a * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .csc (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (n + 2) = X3 at *
  generalize I.sin (a * x) = X4 at *
  generalize I.cos (a * x) = X5 at *
  generalize I.fn .cot (a * x) = X6 at *
  generalize eD1 : c * X4 + (-(a * c)) * x * X5 = D1 at *
  generalize eD2 : a * X5 * x - X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction_holds_real : rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction.HoldsForAllExponents .real := rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction_holds_complex : rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule086XPowerTimesCscPowerOverSquareOfSumOfSinAndXReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
