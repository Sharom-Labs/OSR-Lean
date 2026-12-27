module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.BranchCutShapes

@[expose] public section
noncomputable section

/-! Variants of rules in section 3.5 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm` with a change: only points x are taken where c xⁿ is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of ln(c
xⁿ), although the integrand is differentiable there. -/
def rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts : CalculusRule := {rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm with
  id := rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm.id ++ "AwayFromBranchCuts"
  conditions := [.eq (.var "r") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))), .ne (.var "p") (.int (-1)), .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.var "q"))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "m") (.int 0), .ne (.var "e") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0), .ne (.var "r") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "q") (.int 0), .ne (.var "p") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]}

/-- The heads `rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts.conditions
      (.app2 .add (.app2 .mul (.int 0) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts.body)
      rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts.result rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts.integrals := by
  refine L.reduction_holds (derivative% rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "n" = n, env "d" = d, env "m" = m, env "e" = e, env "r" = r, env "a" = a, env "b" = b, env "q" = q, env "p" = p at *
  obtain ⟨rfl, H1, hq1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  have hn1 : a * e ≠ 0 := by
    rw [show a * e = a * e by ring]
    exact mul_ne_zero (H8) (H4)
  obtain rfl : m = b * d * n * q / (a * e) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, ⟨H15, H16⟩, H17⟩, ⟨H18, ⟨H19, H20⟩, H21⟩, H22⟩, H23⟩ := hF
  have hp1 := L.shift (v := x) (e := b * d * n * q / (a * e) + -1) (r := P.pow x (b * d * n * q / (a * e)) * x⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hp3 := L.shift (v := I.ln (c * P.pow x n)) (e := q + -1 * 1) (r := P.pow (I.ln (c * P.pow x n)) q * (I.ln (c * P.pow x n))⁻¹) 1 (-1) H21 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := I.ln (c * P.pow x n)) (e := q + -1) (r := P.pow (I.ln (c * P.pow x n)) q * (I.ln (c * P.pow x n))⁻¹) 1 (-1) H21 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp3.2, hp4.2, and_true]
  have hp5 := L.shift (v := a * P.pow x (b * d * n * q / (a * e)) + b * P.pow (I.ln (c * P.pow x n)) q) (e := p + 1) (r := P.pow (a * P.pow x (b * d * n * q / (a * e)) + b * P.pow (I.ln (c * P.pow x n)) q) p * (a * P.pow x (b * d * n * q / (a * e)) + b * P.pow (I.ln (c * P.pow x n)) q)) 1 1 H22 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := a * P.pow x (b * d * n * q / (a * e)) + b * P.pow (I.ln (c * P.pow x n)) q) (e := p + 1 + -1) (r := P.pow (a * P.pow x (b * d * n * q / (a * e)) + b * P.pow (I.ln (c * P.pow x n)) q) p) 1 0 H22 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, hp6.2, and_true]
  have hn2 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : b * n * q * (p + 1) ≠ 0 := by
    rw [show b * n * q * (p + 1) = b * n * q * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H9) (H6)) (H10)) (hn2)
  refine ⟨⟨⟨⟨⟨H14, ⟨H12, H20⟩, H21⟩, hp5.1⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H20 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H12)
  have hx2 : I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H21)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow x (b * d * n * q / (a * e)) = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize P.pow X3 q = X4 at *
  generalize P.pow (a * X2 + b * X4) p = X5 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts.heads rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ env hc t hF he => by
      have h1 := ReductionHoldsForAllExponents.hasDerivAt_of_added_zero_term (rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) hc hF (hF.mono fun v hv => hv.1.1.2.2.1)
      exact by
        have h2 := h1.2 (fun _ _ => 0) (by simp [rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm])
        simpa [assignmentWithIntegralValues, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedFormAwayFromBranchCuts, rubi03_05Rule027SumOfXPowerAndLogOfXPowerTimesPowerOfSumOfXPowerAndLogOfXPowerOverXClosedForm] using h2

end

end OSR.Rubi
