module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Rubi section 4.1.0.3: linear combinations and reductions, for every exponent, over ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm.conditions rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm.body rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm.result rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = 2 - n := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := (2 - n) + -1 * 1) (r := P.pow (a * (I.sin (e + f * x))⁻¹) (2 - n) * (a * (I.sin (e + f * x))⁻¹)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + -1 * 1) (r := P.pow (b * (I.cos (e + f * x))⁻¹) n * (b * (I.cos (e + f * x))⁻¹)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a * (I.sin (e + f * x))⁻¹) (e := (2 - n) + -1 * 1 + -1) (r := P.pow (a * (I.sin (e + f * x))⁻¹) (2 - n) * ((a * (I.sin (e + f * x))⁻¹) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * (I.cos (e + f * x))⁻¹) (e := n + -1 * 1 + -1) (r := P.pow (b * (I.cos (e + f * x))⁻¹) n * ((b * (I.cos (e + f * x))⁻¹) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : f * (n + -1 * 1) ≠ 0 := by
    rw [show f * (n + -1 * 1) = (n - 1) * f by ring]
    exact mul_ne_zero ((sub_ne_zero.2 H1)) (H3)
  refine ⟨⟨⟨⟨⟨H7, hp1.1⟩, H9, hp2.1⟩, hn1⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H9 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (P.pow (a * (I.sin (e + f * x))⁻¹) (2 - n) * P.pow (b * (I.cos (e + f * x))⁻¹) n) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H9)
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H7)
  have hn2 : n + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (b * X2⁻¹) n = X3 at *
  generalize P.pow (a * X1⁻¹) (2 - n) = X4 at *
  generalize eD1 : n + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm_holds_real : rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm.HoldsForAllExponents .real := (rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm_holds_complex : rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi04_01_00_03Rule001CscPowerTimesSecPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end OSR.Rubi
