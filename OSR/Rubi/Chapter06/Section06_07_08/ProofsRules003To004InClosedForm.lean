module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm_holds_of_laws_logDerivativeLaws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.conditions rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.body rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.result rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨⟨H2, H3⟩, L.sinh_defined _⟩, H1⟩, ⟨⟨H2, H3⟩, L.cosh_defined _⟩, H1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.fn .sinh (d * (a + b * X2)) = X3 at *
  generalize I.fn .cosh (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

/-- 6.7.8 #3 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts : CalculusRule := {rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm with
  id := rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts])
      (by simp [rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals (rubi06_07_08Rule003SinhOfLinearInLogOfXPowerClosedForm_holds_of_laws_logDerivativeLaws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      fun _ h =>
      List.mem_append_left _ h

theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm_holds_of_laws_logDerivativeLaws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.conditions rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.body rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.result rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨⟨H2, H3⟩, L.cosh_defined _⟩, H1⟩, ⟨⟨H2, H3⟩, L.sinh_defined _⟩, H1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.fn .cosh (d * (a + b * X2)) = X3 at *
  generalize I.fn .sinh (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

/-- 6.7.8 #4 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts : CalculusRule := {rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm with
  id := rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm.conditions ++ [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]}

def rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts])
      (by simp [rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedFormAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals (rubi06_07_08Rule004CoshOfLinearInLogOfXPowerClosedForm_holds_of_laws_logDerivativeLaws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      fun _ h =>
      List.mem_append_left _ h

end OSR.Rubi
