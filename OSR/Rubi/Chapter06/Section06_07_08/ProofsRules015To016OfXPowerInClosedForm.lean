module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: `(e x)^m` times `sinh` or `cosh` of a logarithm, over ℝ and over ℂ off its cut -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.conditions rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.body rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.result [] := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, H2, H3⟩ := hc
  obtain ⟨H8, ⟨H4, H5⟩, -⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp6.2, hp7.2]
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 H1
  refine ⟨⟨⟨⟨⟨hp6.1, ⟨H4, H5⟩, L.sinh_defined _⟩, hD2⟩, ⟨hp6.1, ⟨H4, H5⟩, L.cosh_defined _⟩, hD2⟩,
    fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring

theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.heads rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.heads], fun E _ =>
    ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals (rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)) fun _ h => h⟩

theorem rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.heads rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm]) (by simp [rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm]) (by decide) (by decide))
    fun E _ => ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals (rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) fun _ h => h

theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.conditions rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.body rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.result [] := by
  refine L.reduction_holds (derivative% rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, Bool.false_and,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "e" = e, env "m" = m at *
  obtain ⟨H1, H0, H2, H3⟩ := hc
  obtain ⟨H8, ⟨H4, H5⟩, -⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp6.2, hp7.2]
  have hD2 : b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 =
      e * (b ^ 2 * d ^ 2 * n ^ 2 + -1 * (m + 1) ^ 2) by ring]
    exact mul_ne_zero H0 H1
  refine ⟨⟨⟨⟨⟨hp6.1, ⟨H4, H5⟩, L.cosh_defined _⟩, hD2⟩, ⟨hp6.1, ⟨H4, H5⟩, L.sinh_defined _⟩, hD2⟩,
    fun _ => FunctionHasDerivativeAt.ln lc H5 rfl, fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 := L.pow_ne H4
  have hx2 := L.pow.ne_zero _ _ H4
  generalize I.fn .sinh (d * (a + b * I.ln (c * P.pow x n))) = S at *
  generalize I.fn .cosh (d * (a + b * I.ln (c * P.pow x n))) = C at *
  generalize P.pow x n = X at *
  generalize P.pow (e * x) m = Y at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + -1 * (m + 1) ^ 2 = D1 at *
  rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + -1 * e * (m + 1) ^ 2 = e * D1 by rw [← eD1]; ring]
  field_simp
  subst eD1
  ring

theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.heads rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.heads], fun E _ =>
    ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals (rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)) fun _ h => h⟩

theorem rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.heads rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm]) (by simp [rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm]) (by decide) (by decide))
    fun E _ => ReductionHoldsForAllExponents.antiderivativeHolds_of_reduction_without_integrals (rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)) fun _ h => h

end

end OSR.Rubi
