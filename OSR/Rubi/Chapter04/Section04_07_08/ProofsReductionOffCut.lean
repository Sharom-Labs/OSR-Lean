module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedReductionOffCut
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules031To052BySubstitution
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.7.8: reductions for every exponent, over ℝ and over ℂ off the cut of the logarithm -/

namespace OSR.Rubi

set_option linter.unusedVariables false

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.conditions rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.body rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.result rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, -, -⟩ := hc
  obtain ⟨H8, ⟨H4, H5⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hr : I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2 = 1 - I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2 := by
    linear_combination L.fn.sq (d * (a + b * I.ln (c * P.pow x n)))
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 hD
  refine ⟨⟨H8, ⟨H4, H5⟩, hp4.1⟩, ⟨⟨⟨⟨⟨hp6.1, ⟨H4, H5⟩, H7⟩, hD2⟩, ⟨⟨hp6.1, H4, H5⟩, ⟨H4, H5⟩, hp2.1⟩, hD2⟩, H1⟩,
    fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (lc.ln_ne _ H5)
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.sin (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.sin (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads], fun E _ => rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts]) (by simp [rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.conditions rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.body rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.result rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, ite_false, ite_true, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, -, -⟩ := hc
  obtain ⟨H8, ⟨H4, H5⟩, H7⟩ := hF
  have hS := L.pow.ne_zero _ _ H7
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (e := p + -1 * 1) (r := P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (e := p + -1) (r := P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (e := p + -1 * 2) (r := P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (e := p + -1 * 1 + -1) (r := P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p *
      (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hr : I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2 = 1 - I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2 := by
    linear_combination L.fn.sq (d * (a + b * I.ln (c * P.pow x n)))
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hD : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 hD
  refine ⟨⟨H8, ⟨H4, H5⟩, hp4.1⟩, ⟨⟨⟨⟨⟨hp6.1, ⟨H4, H5⟩, H7⟩, hD2⟩, ⟨⟨hp6.1, H4, H5⟩, ⟨H4, H5⟩, hp2.1⟩, hD2⟩, H1⟩,
    fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (lc.ln_ne _ H5)
  have hx2 := L.pow.ne_zero _ _ H4
  have hx3 := L.pow_ne H7
  generalize P.pow (I.cos (d * (a + b * I.ln (c * P.pow x n)))) p = W at *
  generalize I.cos (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.sin (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring_nf
  simp only [hr]
  ring

theorem rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads], fun E _ => rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts]) (by simp [rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule016XPowerTimesPowerOfCosOfLinearInLogOfXPowerReductionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionAwayFromBranchCuts.heads rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi04_07_08Rule051XPowerTimesSinOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws (complexAwayFromLogCut E) (powerAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).fn
      (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionAwayFromBranchCuts.heads rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi04_07_08Rule052XPowerTimesCosOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws (complexAwayFromLogCut E) (powerAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).fn
      (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
