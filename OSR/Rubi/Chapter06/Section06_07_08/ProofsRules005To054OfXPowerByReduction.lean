module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: reduction formulas, for every exponent, over ℝ and over ℂ off the cut of the logarithm -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction.conditions rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction.body rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction.result rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hr := L.fn.hsq (d * (a + b * I.ln (c * P.pow x n)))
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨⟨⟨H4, H5⟩, H6⟩, H7⟩, hD⟩, ⟨⟨⟨H4, H5⟩, L.cosh_defined _⟩, ⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, hD⟩, hD⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction.heads rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction.heads], fun E _ => rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction.heads rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction]) (by simp [rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule005PowerOfSinhOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction.conditions rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction.body rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction.result rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hr : I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 = I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 - 1 := by
    rw [L.fn.hsq]; ring
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 ≠ 0 := fun h => H1 (by linear_combination h)
  refine ⟨⟨⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨⟨⟨H4, H5⟩, H6⟩, H7⟩, hD⟩, ⟨⟨⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, ⟨H4, H5⟩, L.sinh_defined _⟩, hD⟩, hD⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction.heads rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction.heads], fun E _ => rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction.heads rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction]) (by simp [rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule006PowerOfCoshOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy.conditions rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy.body rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy.result rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, H2, H3⟩ := hc
  obtain ⟨H8, ⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hr := L.fn.hsq (d * (a + b * I.ln (c * P.pow x n)))
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 hD
  refine ⟨⟨H8, ⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨hp6.1, ⟨⟨H4, H5⟩, H6⟩, H7⟩, hD2⟩, ⟨⟨hp6.1, ⟨H4, H5⟩, L.cosh_defined _⟩, ⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, hD2⟩, H1⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .sinh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy.heads rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy.heads], fun E _ => rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy.heads rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy]) (by simp [rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction.conditions rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction.body rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction.result rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, H2, H3⟩ := hc
  obtain ⟨H8, ⟨⟨H4, H5⟩, H6⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hr : I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 = I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) ^ 2 - 1 := by
    rw [L.fn.hsq]; ring
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 hD
  refine ⟨⟨H8, ⟨⟨H4, H5⟩, H6⟩, hp4.1⟩, ⟨⟨⟨⟨⟨hp6.1, ⟨⟨H4, H5⟩, H6⟩, H7⟩, hD2⟩, ⟨⟨hp6.1, ⟨H4, H5⟩, L.sinh_defined _⟩, ⟨⟨H4, H5⟩, H6⟩, hp2.1⟩, hD2⟩, H1⟩, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.fn .cosh (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction.heads rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction.heads], fun E _ => rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction.heads rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction]) (by simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction.conditions rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction.body rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction.result rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_false, ite_true,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  obtain ⟨rfl, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, ⟨H5, H6⟩, H7⟩, -⟩ := hF
  have hx := L.pow.ne_zero _ _ H5
  refine ⟨⟨H4, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨H5, H6⟩, L.cosh_defined _⟩, mul_ne_zero H1 H2⟩, H2⟩,
    fun _ => FunctionHasDerivativeAt.ln lc H6 rfl⟩, ?_⟩
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  field_simp
  ring

theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction.heads rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction.heads], fun E _ => rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction.heads rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction.conditions rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction.body rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction.result rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_false, ite_true,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  obtain ⟨rfl, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, ⟨H5, H6⟩, H7⟩, -⟩ := hF
  have hx := L.pow.ne_zero _ _ H5
  refine ⟨⟨H4, ⟨H5, H6⟩, H7⟩, ⟨⟨⟨⟨⟨H5, H6⟩, L.sinh_defined _⟩, mul_ne_zero H1 H2⟩, H2⟩,
    fun _ => FunctionHasDerivativeAt.ln lc H6 rfl⟩, ?_⟩
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  field_simp
  ring

theorem rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction.heads rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction.heads], fun E _ => rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction.heads rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi06_07_08Rule054XPowerTimesCoshOfProductOfXPowerAndLogTimesLogReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
