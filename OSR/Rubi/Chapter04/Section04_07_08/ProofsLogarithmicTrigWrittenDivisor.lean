module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Logarithmic sine and cosine reductions at the written divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The logarithmic power recurrence needs the written divisor, not a natural order. -/
def rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor : CalculusRule := { rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction with
  id := "integration.rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:3"
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0)] }

private theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor.conditions rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor.body rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor.result rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor, rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp3 := L.shift (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := p + -1 * 1)
    (r := P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p * (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H4 rfl
    (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := p + -1)
    (r := P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p * (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H4 rfl
    (by push_cast; ring) (by simp)
  have hp5 := L.shift (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := p + -1 * 1 + -1)
    (r := P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p * ((I.sin (d * (a + b * I.ln (c * P.pow x n)))) ^ 2)⁻¹) 1 (-2) H4 rfl
    (by push_cast; ring) (by simp)
  have hp6 := L.shift (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := p + -1 * 2)
    (r := P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p * ((I.sin (d * (a + b * I.ln (c * P.pow x n)))) ^ 2)⁻¹) 1 (-2) H4 rfl
    (by push_cast; ring) (by simp)
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H2, H3⟩, H4⟩, H1⟩, ⟨⟨H2, H3⟩, ⟨H2, H3⟩, hp3.1⟩, H1⟩, H1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p * b ^ 2 * d ^ 2 * n ^ 2
      * p * (p - 1))) / (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2 *
      (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln
      (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.sin (d * (a + b * X2)) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.cos (d * (a + b * X2)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor_holds_real : rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor.HoldsForAllExponents .real := rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.real .real

/-- 4.7.8 #3 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts : CalculusRule := {rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor with
  id := "integration.rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:3"
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] }

def rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts.heads rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h =>
        hc c (by simpa [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisor, rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts] using List.mem_append_left [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] h)


/-- The logarithmic power recurrence needs the written divisor, not a natural order. -/
def rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor : CalculusRule := { rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction with
  id := "integration.rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:4"
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0)] }

private theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor.conditions rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor.body rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor.result rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor, rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  have H1 := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp3 := L.shift (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := p + -1 * 1)
    (r := P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p * (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H4 rfl
    (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := p + -1)
    (r := P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p * (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H4 rfl
    (by push_cast; ring) (by simp)
  have hp5 := L.shift (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := p + -1 * 1 + -1)
    (r := P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p * ((I.cos (d * (a + b * I.ln (c * P.pow x n)))) ^ 2)⁻¹) 1 (-2) H4 rfl
    (by push_cast; ring) (by simp)
  have hp6 := L.shift (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := p + -1 * 2)
    (r := P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p * ((I.cos (d * (a + b * I.ln (c * P.pow x n)))) ^ 2)⁻¹) 1 (-2) H4 rfl
    (by push_cast; ring) (by simp)
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H2, H3⟩, H4⟩, H1⟩, ⟨⟨⟨H2, H3⟩, hp3.1⟩, H2, H3⟩, H1⟩, H1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p * b ^ 2 * d ^ 2 * n ^ 2
      * p * (p - 1))) / (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2 *
      (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln
      (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.cos (d * (a + b * X2)) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.sin (d * (a + b * X2)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor_holds_real : rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor.HoldsForAllExponents .real := rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor_holds_of_laws InterpretationLaws.real .real

/-- 4.7.8 #4 over `ℂ` where `c x^n` is not on the branch cut of the logarithm. -/
def rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts : CalculusRule := {rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor with
  id := "integration.rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:4"
  offCutComplex := [.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] }

def rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts.heads rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => fun env hc =>
      rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h =>
        hc c (by simpa [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisor, rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReductionAtWrittenDivisorAwayFromBranchCuts] using List.mem_append_left [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] h)


end OSR.Rubi
