module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.TrigReduction

@[expose] public section

/-!
# Proofs over ℝ and, off the branch cuts of their logarithms and arctangents, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Antiderivative of (a + b log(c x^n))/x. -/
theorem rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm.conditions rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm.body
        rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm.result rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H4, H5⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H4)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  field_simp

theorem rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm.heads rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm.heads], fun E _ =>
      (rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)).antiderivative_holds_of_no_integrals⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm.heads rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      (rubi03_01_02Rule001LinearInLogOfXPowerOverXClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)).antiderivative_holds_of_no_integrals

/-- Antiderivative of (d x)^m (a + b log(c x^n)). -/
theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm.conditions rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm.body
        rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm.result rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : d * (m + 1) ≠ 0 := by
    rw [show d * (m + 1) = d * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : d * (m + 1) ^ 2 ≠ 0 := by
    rw [show d * (m + 1) ^ 2 = d * (m + 1) ^ 2 by ring]
    exact mul_ne_zero (H2) (pow_ne_zero _ hn1)
  refine ⟨⟨⟨⟨⟨hp1.1, H8, H9⟩, hn2⟩, hp1.1, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm.heads rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm.heads], fun E _ =>
      (rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)).antiderivative_holds_of_no_integrals⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm.heads rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      (rubi03_01_02Rule004XPowerTimesLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)).antiderivative_holds_of_no_integrals

end OSR.Rubi
