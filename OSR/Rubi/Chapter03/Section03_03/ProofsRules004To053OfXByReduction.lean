module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
public import OSR.Rubi.Chapter03.Section03_03.StatedRules004To053
public import OSR.Rubi.Chapter03.Section03_03.StatedRules030To059AndUnreleasedRule061
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmLinear
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.LogarithmRatios

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: integration by parts and locally constant differences -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.3 #4, off the branch cuts. -/
theorem rubi03_03Rule004LinearInLogOfLinearOverXReduction_holds_complex : rubi03_03Rule004LinearInLogOfLinearOverXReduction.HoldsForAllExponentsWithHeads rubi03_03Rule004LinearInLogOfLinearOverXReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence ⟨rfl, rfl, by simp [rubi03_03Rule004LinearInLogOfLinearOverXReduction]⟩ (by simp [AllHeadsHaveMeaning, rubi03_03Rule004LinearInLogOfLinearOverXReduction.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.complexWithHeads E
    have K' := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have nz : ∀ z : ℂ, z ∈ Complex.slitPlane → (FieldInterpretation.complex.withHeadInterpretation E).lnDefined z :=
      fun _ => Complex.slitPlane_ne_zero
    simp [rubi03_03Rule004LinearInLogOfLinearOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    have h := hF.self_of_nhds
    have hcd : c * d ≠ 0 := by
      rintro h0
      rw [h0] at hcs
      exact absurd hcs.2.2 (lt_irrefl _)
    have hd := right_ne_zero_of_mul hcd
    have h2 : ∀ v : ℂ, c * (d + e * v) = c * d * (1 + e * v * d⁻¹) := fun v => by field_simp
    have h3 : ∀ v : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (c * (d + e * v)) → 1 + e * v * d⁻¹ ≠ 0 := fun v hv => by
      have hv : c * (d + e * v) ≠ 0 := hv
      rw [h2] at hv; exact right_ne_zero_of_mul hv
    refine ⟨hF.mono fun v w => ⟨⟨.inl hd, h3 v w.1.1⟩, w.1.2⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨hcd, nz _ w.2⟩, ?_⟩⟩
    refine (((L.ln _ h.2).const_mul (a + b * (FieldInterpretation.complex.withHeadInterpretation E).ln (c * d))).fun_add
      (hΦ.const_mul b)).congr_deriv ?_
    rw [h2, ln_pos_mul_complex E _ _ hcs (h3 _ h.1.1)]
    ring

/-- RUBI 3.3 #4, with `ln |·|` over ℝ. -/
theorem rubi03_03Rule004LinearInLogOfLinearOverXReductionRealForm_holds_real : rubi03_03Rule004LinearInLogOfLinearOverXReductionRealForm.HoldsForAllExponentsWithHeads rubi03_03Rule004LinearInLogOfLinearOverXReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule004LinearInLogOfLinearOverXReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule004LinearInLogOfLinearOverXReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    have h := hF.self_of_nhds
    have h2 : ∀ v : ℝ, c * (d + e * v) = c * d * (1 + e * v * d⁻¹) := fun v => by field_simp
    have h3 : ∀ v : ℝ, c * (d + e * v) ≠ 0 → c * d ≠ 0 ∧ 1 + e * v * d⁻¹ ≠ 0 := fun v hv => by
      rw [h2] at hv; exact mul_ne_zero_iff.1 hv
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs, (h3 v (L.ln_ne _ w.1)).2⟩, w.2⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨(h3 v (L.ln_ne _ w.1)).1, ne_zero_of_or K w.2⟩, ?_⟩⟩
    refine (((Real.hasDerivAt_log (ne_zero_of_or K h.2)).const_mul (a + b * Real.log (c * d))).fun_add
      (hΦ.const_mul b)).congr_deriv ?_
    have h4 : (FieldInterpretation.real.withHeadInterpretation E).ln (c * (d + e * t)) = Real.log (c * d) + Real.log (1 + e * t * d⁻¹) := by
      have h5 := h3 t (L.ln_ne _ h.1)
      rw [h2]
      exact Real.log_mul h5.1 h5.2
    rw [h4]
    ring⟩

/-- RUBI 3.3 #6, off the branch cuts. -/
theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy_holds_complex : rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy.HoldsForAllExponentsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, -eventually_and] at hcs hF
      have hk : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := hcs.1
      simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one, -mul_inv_rev]
      exact ⟨.inl hk, hasNonzeroDerivativeNear_scaled_linear hcs.2.1 hcs.2.2.2 hk⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.1.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs.1, w.2.1⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1⟩, .inl hcs.2.2.2⟩, ?_⟩⟩
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n) (w := (d + e * t)⁻¹) hcs.2.2.2 hy (L.ln _ h.2.1)
      (log_deriv_scaled (ne_zero_of_or K h.1.2)) (hS.congr_deriv (by ring)) hΦ

/-- RUBI 3.3 #6, with `ln |·|` over ℝ. -/
theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealForm_holds_real : rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.HoldsForAllExponentsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1 h.1.2
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, .inl (K.ne_zero _ _ w.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1⟩, .inl hcs.2.2⟩, ?_⟩⟩
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n) (w := (d + e * t)⁻¹) hcs.2.2 hy (Real.hasDerivAt_log hy)
      (log_deriv_scaled (ne_zero_of_or K h.2)) (hS.congr_deriv (by ring)) hΦ⟩

/-- Rubi 4.17.3.0, 3.3 #6, off the branch cuts. -/
theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction_holds_complex : rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, -eventually_and] at hcs hF
      have hk : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := hcs.1
      simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one, -mul_inv_rev]
      exact ⟨.inl hk, hasNonzeroDerivativeNear_scaled_linear hcs.2.1 hcs.2.2.2 hk⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.1.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs.1, w.2.1⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1⟩, .inl hcs.2.2.2⟩, ?_⟩⟩
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n) (w := (d + e * t)⁻¹) hcs.2.2.2 hy (L.ln _ h.2.1)
      (log_deriv_scaled (ne_zero_of_or K h.1.2)) (hS.congr_deriv (by ring)) hΦ

/-- Rubi 4.17.3.0, 3.3 #6, with `ln |·|` over ℝ. -/
theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealForm_holds_real : rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1 h.1.2
    refine ⟨hF.mono fun v w => ⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, .inl (K.ne_zero _ _ w.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1⟩, .inl hcs.2.2⟩, ?_⟩⟩
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n) (w := (d + e * t)⁻¹) hcs.2.2 hy (Real.hasDerivAt_log hy)
      (log_deriv_scaled (ne_zero_of_or K h.2)) (hS.congr_deriv (by ring)) hΦ⟩

/-- RUBI 3.3 #8, off the branch cuts. -/
theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy_holds_complex : rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy.HoldsForAllExponentsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, -eventually_and] at hcs hF
      have hk : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := hcs.1
      simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one, -mul_inv_rev]
      exact ⟨.inl hk, hasNonzeroDerivativeNear_scaled_linear hcs.2.1 hcs.2.2.2 hk⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (powerAwayFromLogCut E).powDefined v p → (powerAwayFromLogCut E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.1.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1.1 h.1.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1.1, shift _ w.1.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1⟩, .inl hcs.2.2.2⟩, ?_⟩⟩
    have hS' := hasDerivAt_pow_of_hasDerivAt K hS h.1.1.2
    have hU := K.ne_zero _ _ h.1.1.2
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n * p) hcs.2.2.2 hy (L.ln _ h.2.1)
      (log_deriv_scaled (ne_zero_of_or K h.1.2)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))

/-- RUBI 3.3 #8, with `ln |·|` over ℝ. -/
theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealForm_holds_real : rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.HoldsForAllExponentsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (PowerExtension.realWithHeads E).powDefined v p → (PowerExtension.realWithHeads E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1.1, shift _ w.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1⟩, .inl hcs.2.2⟩, ?_⟩⟩
    have hS' := hasDerivAt_pow_of_hasDerivAt K hS h.1.2
    have hU := K.ne_zero _ _ h.1.2
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n * p) hcs.2.2 hy (Real.hasDerivAt_log hy)
      (log_deriv_scaled (ne_zero_of_or K h.2)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))⟩

/-- Rubi 4.17.3.0, 3.3 #8, off the branch cuts. -/
theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction_holds_complex : rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, -eventually_and] at hcs hF
      have hk : env "e" * env "f" + -(env "d" * env "g") ≠ 0 := hcs.1
      simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction, evalWithPowers, DefinedWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one, -mul_inv_rev]
      exact ⟨.inl hk, hasNonzeroDerivativeNear_scaled_linear hcs.2.1 hcs.2.2.2 hk⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (powerAwayFromLogCut E).powDefined v p → (powerAwayFromLogCut E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.1.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1.1 h.1.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1.1, shift _ w.1.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, w.2.1⟩, w.1.1⟩, .inl hcs.2.2.2⟩, ?_⟩⟩
    have hS' := hasDerivAt_pow_of_hasDerivAt K hS h.1.1.2
    have hU := K.ne_zero _ _ h.1.1.2
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n * p) hcs.2.2.2 hy (L.ln _ h.2.1)
      (log_deriv_scaled (ne_zero_of_or K h.1.2)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))

/-- Rubi 4.17.3.0, 3.3 #8, with `ln |·|` over ℝ. -/
theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealForm_holds_real : rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (PowerExtension.realWithHeads E).powDefined v p → (PowerExtension.realWithHeads E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : e * (f + g * t) * (e * f + -(d * g))⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K h.2)) (inv_ne_zero hcs.1)
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1.1, shift _ w.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨⟨.inl hcs.1, mul_ne_zero (mul_ne_zero hcs.2.1 (ne_zero_of_or K w.2)) (inv_ne_zero hcs.1)⟩, w.1⟩, .inl hcs.2.2⟩, ?_⟩⟩
    have hS' := hasDerivAt_pow_of_hasDerivAt K hS h.1.2
    have hU := K.ne_zero _ _ h.1.2
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n * p) hcs.2.2 hy (Real.hasDerivAt_log hy)
      (log_deriv_scaled (ne_zero_of_or K h.2)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))⟩

/-- RUBI 3.3 #38, off the branch cuts. -/
theorem rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReduction_holds_complex : rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReduction.HoldsForAllExponentsWithHeads rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReduction.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    refine ⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨w.2.1, w.1.1⟩, ?_⟩⟩
    refine ((((L.ln _ h.2.1).fun_mul (deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2)).fun_mul
      (deriv_add_ln_linear K L f g h.1.1.1 h.1.1.2)).fun_add (hΦ.const_mul (e * n)).fun_neg).congr_deriv ?_
    ring

/-- RUBI 3.3 #38, with `ln |·|` over ℝ. -/
theorem rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm_holds_real : rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm.HoldsForAllExponentsWithHeads rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule048TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    refine ⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1⟩, .inl (K.ne_zero _ _ w.1.1)⟩, fun Φ hΦ =>
      ⟨hF.mono fun v w => ⟨ne_zero_of_or K w.2, w.1⟩, ?_⟩⟩
    refine ((((Real.hasDerivAt_log (ne_zero_of_or K h.2)).fun_mul (deriv_add_ln_linear K L a b h.1.1 h.1.2)).fun_mul
      (deriv_add_ln_linear K L f g h.1.1 h.1.2)).fun_add (hΦ.const_mul (e * n)).fun_neg).congr_deriv ?_
    ring⟩

/-- RUBI 3.3 #40, off the branch cuts. -/
theorem rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReduction_holds_complex : rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReduction.HoldsForAllExponentsWithHeads rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReduction.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "i" = i, env "j" = j, env "n" = n, env "m" = m at *
    have h := hF.self_of_nhds
    have hw : j * (i + j * t)⁻¹ = e * (d + e * t)⁻¹ := by
      have h1 := K.ne_zero _ _ h.1.1.1.1
      have h2 := K.ne_zero _ _ h.1.1.2.1
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h2 h1]
      linear_combination -hcs.1
    refine ⟨⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1.1⟩, .inl (K.ne_zero _ _ w.1.1.1.1)⟩,
      hF.mono fun v w => ⟨⟨w.2.1, w.1.1.2⟩, .inl (K.ne_zero _ _ w.1.1.2.1)⟩⟩, fun Φ h1 h2 =>
      ⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1.1⟩, w.1.1.2⟩, ?_⟩⟩
    refine (((((L.ln _ h.2.1).fun_mul (deriv_add_ln_linear K L a b h.1.1.1.1 h.1.1.1.2)).fun_mul
      (deriv_add_ln_linear K L f g h.1.1.2.1 h.1.1.2.2)).fun_add (h1.const_mul (e * g * m)).fun_neg).fun_add
        (h2.const_mul (b * j * n)).fun_neg).congr_deriv ?_
    linear_combination (complexAwayFromLogCut E).ln t * (g * m * (a + b * (complexAwayFromLogCut E).ln (c * (powerAwayFromLogCut E).pow (d + e * t) n)) -
      b * n * (f + g * (complexAwayFromLogCut E).ln (h' * (powerAwayFromLogCut E).pow (i + j * t) m))) * hw

/-- RUBI 3.3 #40, with `ln |·|` over ℝ. -/
theorem rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm_holds_real : rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm.HoldsForAllExponentsWithHeads rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule050TwoFactorsOfLinearInLogOfLinearPowerOverXReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h', env "i" = i, env "j" = j, env "n" = n, env "m" = m at *
    have h := hF.self_of_nhds
    have hw : j * (i + j * t)⁻¹ = e * (d + e * t)⁻¹ := by
      have h1 := K.ne_zero _ _ h.1.1.1
      have h2 := K.ne_zero _ _ h.1.2.1
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h2 h1]
      linear_combination -hcs
    refine ⟨⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1.1⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩,
      hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1.2⟩, .inl (K.ne_zero _ _ w.1.2.1)⟩⟩, fun Φ h1 h2 =>
      ⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1.1⟩, w.1.2⟩, ?_⟩⟩
    refine (((((Real.hasDerivAt_log (ne_zero_of_or K h.2)).fun_mul (deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2)).fun_mul
      (deriv_add_ln_linear K L f g h.1.2.1 h.1.2.2)).fun_add (h1.const_mul (e * g * m)).fun_neg).fun_add
        (h2.const_mul (b * j * n)).fun_neg).congr_deriv ?_
    linear_combination Real.log t * (g * m * (a + b * (FieldInterpretation.real.withHeadInterpretation E).ln (c * (PowerExtension.realWithHeads E).pow (d + e * t) n)) -
      b * n * (f + g * (FieldInterpretation.real.withHeadInterpretation E).ln (h' * (PowerExtension.realWithHeads E).pow (i + j * t) m))) * hw⟩

/-- RUBI 3.3 #43, off the branch cuts. -/
theorem rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion_holds_complex : rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion.HoldsForAllExponentsWithHeads rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence ⟨rfl, rfl, by simp [rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion]⟩ (by simp [AllHeadsHaveMeaning, rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.complexWithHeads E
    have K' := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    have nz : ∀ z : ℂ, z ∈ Complex.slitPlane → (FieldInterpretation.complex.withHeadInterpretation E).lnDefined z :=
      fun _ => Complex.slitPlane_ne_zero
    simp [rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    generalize env "c" = c, env "d" = d, env "e" = e, env "h" = h', env "i" = i, env "j" = j, env "n" = n, env "m" = m at *
    have h := hF.self_of_nhds
    have hy : i + j * t ≠ 0 := K.ne_zero _ _ h.1.1.2.1
    have hD : HasDerivAt (fun v : ℂ => (FieldInterpretation.complex.withHeadInterpretation E).ln (h' * (PowerExtension.complexWithHeads E).pow (i + j * v) m) + -(m * (FieldInterpretation.complex.withHeadInterpretation E).ln (i + j * v))) 0 t := by
      have h1 : HasDerivAt (fun v : ℂ => (FieldInterpretation.complex.withHeadInterpretation E).ln (h' * (PowerExtension.complexWithHeads E).pow (i + j * v) m)) (m * (j * (i + j * t)⁻¹)) t :=
        hasDerivAt_ln_of_logarithmic_derivative L (log_deriv_const_mul h' (log_deriv_pow K (log_deriv_linear hy) h.1.1.2.1)) h.2.2.2
      have h2 : HasDerivAt (fun v : ℂ => (FieldInterpretation.complex.withHeadInterpretation E).ln (i + j * v)) (j * (i + j * t)⁻¹) t :=
        hasDerivAt_ln_of_logarithmic_derivative L (log_deriv_linear hy) h.2.1
      exact (h1.fun_add (h2.const_mul m).fun_neg).congr_deriv (by ring)
    refine ⟨⟨hF.mono fun v w => ⟨⟨nz _ w.2.1, w.1.1.1⟩, w.1.2⟩, hF.mono fun v w => ⟨w.1.1.1, w.1.2⟩⟩, fun Φ h1 h2 =>
      ⟨hF.mono fun v w => ⟨nz _ w.2.1, w.1.1.2⟩, ?_⟩⟩
    refine ((h1.const_mul m).fun_add (hD.fun_mul h2)).congr_deriv ?_
    ring

/-- RUBI 3.3 #43, with `ln |·|` over ℝ. -/
theorem rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansionRealForm_holds_real : rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansionRealForm.HoldsForAllExponentsWithHeads rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule053TwoFactorsOfLogOfLinearPowerOverXExpansionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "c" = c, env "d" = d, env "e" = e, env "h" = h', env "i" = i, env "j" = j, env "n" = n, env "m" = m at *
    have h := hF.self_of_nhds
    have hy : i + j * t ≠ 0 := K.ne_zero _ _ h.1.2.1
    have hD : HasDerivAt (fun v : ℝ => (FieldInterpretation.real.withHeadInterpretation E).ln (h' * (PowerExtension.realWithHeads E).pow (i + j * v) m) + -(m * Real.log (i + j * v))) 0 t := by
      have h1 : HasDerivAt (fun v : ℝ => (FieldInterpretation.real.withHeadInterpretation E).ln (h' * (PowerExtension.realWithHeads E).pow (i + j * v) m)) (m * (j * (i + j * t)⁻¹)) t :=
        hasDerivAt_ln_of_logarithmic_derivative L (log_deriv_const_mul h' (log_deriv_pow K (log_deriv_linear hy) h.1.2.1)) h.1.2.2
      have h2 : HasDerivAt (fun v : ℝ => Real.log (i + j * v)) (j * (i + j * t)⁻¹) t :=
        ((log_deriv_linear hy).log hy).congr_deriv (mul_div_cancel_left₀ _ hy)
      exact (h1.fun_add (h2.const_mul m).fun_neg).congr_deriv (by ring)
    refine ⟨⟨hF.mono fun v w => ⟨⟨K.ne_zero _ _ w.1.2.1, w.1.1⟩, w.2⟩, hF.mono fun v w => ⟨w.1.1, w.2⟩⟩, fun Φ h1 h2 =>
      ⟨hF.mono fun v w => ⟨K.ne_zero _ _ w.1.2.1, w.1.2⟩, ?_⟩⟩
    refine ((h1.const_mul m).fun_add (hD.fun_mul h2)).congr_deriv ?_
    ring⟩

end OSR.Rubi
