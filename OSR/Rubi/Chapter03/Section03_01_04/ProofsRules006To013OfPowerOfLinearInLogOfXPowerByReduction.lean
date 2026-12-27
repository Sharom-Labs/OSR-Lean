module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules006To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: integration by parts with a logarithm, and a locally constant factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0, 3.1.4 #6, off the branch cuts. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction_holds_complex :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, hasNonzeroDerivativeNear_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have M := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (powerAwayFromLogCut E).pow v r * d⁻¹) (e * (r * (powerAwayFromLogCut E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (powerAwayFromLogCut E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (powerAwayFromLogCut E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (complexAwayFromLogCut E).lnDefined (1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (powerAwayFromLogCut E).pow t r = T at *
      field_simp

/-- Rubi 4.17.3.0, 3.1.4 #6, with `ln|·|` over ℝ. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm_holds_real :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have M := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.real.toInt?_eq _ _).1 h⟩
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExtension.realWithHeads E).pow v r * d⁻¹) (e * (r * (PowerExtension.realWithHeads E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExtension.realWithHeads E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (PowerExtension.realWithHeads E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExtension.realWithHeads E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExtension.realWithHeads E).pow t r = T at *
      field_simp⟩

/-- Rubi 4.17.3.0, 3.1.5 #7, off the branch cuts. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05_holds_complex :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, hasNonzeroDerivativeNear_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have M := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (powerAwayFromLogCut E).pow v r * d⁻¹) (e * (r * (powerAwayFromLogCut E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (powerAwayFromLogCut E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (powerAwayFromLogCut E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (complexAwayFromLogCut E).lnDefined (1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (powerAwayFromLogCut E).pow t r = T at *
      field_simp

/-- Rubi 4.17.3.0, 3.1.5 #7, with `ln|·|` over ℝ. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm_holds_real :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have M := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.real.toInt?_eq _ _).1 h⟩
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExtension.realWithHeads E).pow v r * d⁻¹) (e * (r * (PowerExtension.realWithHeads E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExtension.realWithHeads E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (PowerExtension.realWithHeads E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExtension.realWithHeads E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExtension.realWithHeads E).pow t r = T at *
      field_simp⟩

/-- RUBI 3.1.4 #4, off the branch cuts. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy_holds_complex :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, hasNonzeroDerivativeNear_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have M := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (powerAwayFromLogCut E).pow v r * d⁻¹) (e * (r * (powerAwayFromLogCut E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (powerAwayFromLogCut E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (powerAwayFromLogCut E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (complexAwayFromLogCut E).lnDefined (1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (powerAwayFromLogCut E).pow t r = T at *
      field_simp

/-- RUBI 3.1.4 #4, with `ln|·|` over ℝ. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm_holds_real :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have M := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.real.toInt?_eq _ _).1 h⟩
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExtension.realWithHeads E).pow v r * d⁻¹) (e * (r * (PowerExtension.realWithHeads E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExtension.realWithHeads E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (PowerExtension.realWithHeads E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExtension.realWithHeads E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExtension.realWithHeads E).pow t r = T at *
      field_simp⟩

/-- RUBI 3.1.5 #5, off the branch cuts. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5_holds_complex :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, -, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl h1⟩, hasNonzeroDerivativeNear_one_add_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have M := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).1 h⟩
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2.2
    · have h1 := (hpow v h.1.1.1 h.1.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.1.2.1, .inl hd⟩, h.2.1⟩, h.1.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2.2
      have ht := K.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + e * (powerAwayFromLogCut E).pow v r * d⁻¹) (e * (r * (powerAwayFromLogCut E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.1.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (powerAwayFromLogCut E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (powerAwayFromLogCut E).pow f (r + -1) * n * p * (e * r)⁻¹)) (L.ln _ (show (complexAwayFromLogCut E).lnDefined (1 + e * (powerAwayFromLogCut E).pow t r * d⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.2.1.1 h.1.1.2.1.2) h.1.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1.1 h.1.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (powerAwayFromLogCut E).pow t r = T at *
      field_simp

/-- RUBI 3.1.5 #5, with `ln|·|` over ℝ. -/
theorem rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm_holds_real :
    rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm.HoldsForAllExponentsWithHeads rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have M := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r, env "f" = f, env "m" = m at *
    obtain ⟨rfl, hfm, hc, hn, hd, he, hr⟩ := hcs
    have hfm : (∃ k : ℤ, r + -1 = k) ∨ _ := hfm.imp_left fun ⟨k, h⟩ => ⟨k, (FieldInterpretation.real.toInt?_eq _ _).1 h⟩
    have hy : ∀ w : ℝ, d + e * w ≠ 0 → 1 + e * w * d⁻¹ ≠ 0 := fun w h h2 => h (by
      field_simp at h2
      linear_combination h2)
    have hpow : ∀ v, _ → _ → _ := fun v h h' => M.mul_base f v (r + -1) hfm h
      (by simpa using K.shift_defined v r (-1) h')
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ?_, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2.2
    · have h1 := (hpow v h.1.1 h.2.1).1
      exact ⟨⟨⟨⟨h1, ⟨h.2.1, .inl hd⟩, hy _ (ne_zero_of_or K h.2.2)⟩, h.1.2⟩, .inl ⟨he, hr⟩⟩, h1, .inl ⟨he, hr⟩⟩
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2.2
      have ht := K.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + e * (PowerExtension.realWithHeads E).pow v r * d⁻¹) (e * (r * (PowerExtension.realWithHeads E).pow t r * t⁻¹) * d⁻¹) t :=
        ((((K.hasDerivAt_pow_div h.2.1).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have h1 : 1 + e * (PowerExtension.realWithHeads E).pow t r * d⁻¹ ≠ 0 := hy _ h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := (PowerExtension.realWithHeads E).pow f (r + -1) * (e * r)⁻¹)
        (B := -(b * (PowerExtension.realWithHeads E).pow f (r + -1) * n * p * (e * r)⁻¹)) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.2.1.1 h.1.2.1.2) h.1.2.2 hΦ (by ring)) (fun v => by ring) ?_
      rw [(hpow t h.1.1 h.2.1).2, ← sub_eq_add_neg, K.pow_sub_one _ ht]
      generalize (PowerExtension.realWithHeads E).pow t r = T at *
      field_simp⟩

/-- RUBI 3.1.4 #8, off the branch cuts. -/
theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction_holds_complex :
    rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction.HoldsForAllExponentsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl ⟨h2, (PowerAlgebraLaws.complex_with_heads E).ne_zero _ _ h⟩⟩, hasNonzeroDerivativeNear_one_add_inv_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have M := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hc, hn, hd, he, hr⟩ := hcs
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (powerAwayFromLogCut E).pow v r = 0 ∨ (powerAwayFromLogCut E).powDefined (v * (d + e * (powerAwayFromLogCut E).pow v r)) (-1)) →
      v * (d + e * (powerAwayFromLogCut E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h =>
        ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.1.2.2)
      have ht := K.ne_zero _ _ h.1.2.1
      have hT := M.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (powerAwayFromLogCut E).pow v r)⁻¹) (-(d * r * (e * (powerAwayFromLogCut E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_pow_div h.1.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (powerAwayFromLogCut E).pow t r)⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (L.ln _ (show (complexAwayFromLogCut E).lnDefined (1 + d * (e * (powerAwayFromLogCut E).pow t r)⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (powerAwayFromLogCut E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]

/-- RUBI 3.1.4 #8, with `ln|·|` over ℝ. -/
theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm_holds_real :
    rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm.HoldsForAllExponentsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have M := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hc, hn, hd, he, hr⟩ := hcs
    have hy : ∀ w : ℝ, w ≠ 0 → d + e * w ≠ 0 → 1 + d * (e * w)⁻¹ ≠ 0 := fun w h0 h h2 => h (by
      have h3 : (1 + d * (e * w)⁻¹) * (e * w) = d + e * w := by
        field_simp
        ring
      rw [← h3, h2, zero_mul])
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (PowerExtension.realWithHeads E).pow v r = 0 ∨ (PowerExtension.realWithHeads E).powDefined (v * (d + e * (PowerExtension.realWithHeads E).pow v r)) (-1)) →
      v * (d + e * (PowerExtension.realWithHeads E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h =>
        ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.2.2)
      have ht := K.ne_zero _ _ h.2.1
      have hT := M.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (PowerExtension.realWithHeads E).pow v r)⁻¹) (-(d * r * (e * (PowerExtension.realWithHeads E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_pow_div h.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (PowerExtension.realWithHeads E).pow t r)⁻¹ ≠ 0 := hy _ hT h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (PowerExtension.realWithHeads E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]⟩

/-- RUBI 3.1.5 #14, off the branch cuts. -/
theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05_holds_complex :
    rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05.HoldsForAllExponentsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
      obtain ⟨-, -, h1, h2, h3⟩ := hcs
      have hp := hF.mono fun v h => h.2.1
      exact ⟨hp.mono fun v h => ⟨h, .inl ⟨h2, (PowerAlgebraLaws.complex_with_heads E).ne_zero _ _ h⟩⟩, hasNonzeroDerivativeNear_one_add_inv_pow h1 h2 h3 hp⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have M := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hc, hn, hd, he, hr⟩ := hcs
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (powerAwayFromLogCut E).pow v r = 0 ∨ (powerAwayFromLogCut E).powDefined (v * (d + e * (powerAwayFromLogCut E).pow v r)) (-1)) →
      v * (d + e * (powerAwayFromLogCut E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.1.2.1)⟩, fun Φ hΦ => ⟨(hF.and hD).mono fun v h =>
        ⟨⟨⟨⟨h.1.2.1, .inl ⟨he, M.ne_zero _ _ h.1.2.1⟩⟩, h.2.1⟩, h.1.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.1.2.2)
      have ht := K.ne_zero _ _ h.1.2.1
      have hT := M.ne_zero _ _ h.1.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (powerAwayFromLogCut E).pow v r)⁻¹) (-(d * r * (e * (powerAwayFromLogCut E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_pow_div h.1.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (powerAwayFromLogCut E).pow t r)⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (L.ln _ (show (complexAwayFromLogCut E).lnDefined (1 + d * (e * (powerAwayFromLogCut E).pow t r)⁻¹) from h.2.1)) hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (powerAwayFromLogCut E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]

/-- RUBI 3.1.5 #14, with `ln|·|` over ℝ. -/
theorem rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm_holds_real :
    rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm.HoldsForAllExponentsWithHeads rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have M := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "r" = r at *
    obtain ⟨hc, hn, hd, he, hr⟩ := hcs
    have hy : ∀ w : ℝ, w ≠ 0 → d + e * w ≠ 0 → 1 + d * (e * w)⁻¹ ≠ 0 := fun w h0 h h2 => h (by
      have h3 : (1 + d * (e * w)⁻¹) * (e * w) = d + e * w := by
        field_simp
        ring
      rw [← h3, h2, zero_mul])
    have hx : ∀ v, (¬v = 0 ∧ ¬d + e * (PowerExtension.realWithHeads E).pow v r = 0 ∨ (PowerExtension.realWithHeads E).powDefined (v * (d + e * (PowerExtension.realWithHeads E).pow v r)) (-1)) →
      v * (d + e * (PowerExtension.realWithHeads E).pow v r) ≠ 0 := fun v h => h.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
    refine ⟨hF.mono fun v h => ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1.1, ?_⟩,
      .inl (K.ne_zero _ _ h.2.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h =>
        ⟨⟨⟨⟨h.2.1, .inl ⟨he, M.ne_zero _ _ h.2.1⟩⟩, hy _ (M.ne_zero _ _ h.2.1) (right_ne_zero_of_mul (hx v h.2.2))⟩, h.1⟩, .inl ⟨hd, hr⟩⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := right_ne_zero_of_mul (hx t h.2.2)
      have ht := K.ne_zero _ _ h.2.1
      have hT := M.ne_zero _ _ h.2.1
      have hY : HasDerivAt (fun v => 1 + d * (e * (PowerExtension.realWithHeads E).pow v r)⁻¹) (-(d * r * (e * (PowerExtension.realWithHeads E).pow t r)⁻¹ * t⁻¹)) t :=
        ((((((K.hasDerivAt_pow_div h.2.1).const_mul e).fun_inv (mul_ne_zero he hT)).const_mul d).const_add 1)).congr_deriv
          (by field_simp)
      have h1 : 1 + d * (e * (PowerExtension.realWithHeads E).pow t r)⁻¹ ≠ 0 := hy _ hT h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := -(d * r)⁻¹)
        (B := b * n * p * (d * r)⁻¹) (Real.hasDerivAt_log h1) hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      generalize (PowerExtension.realWithHeads E).pow t r = T at *
      field_simp
      rw [add_comm (e * T) d, mul_div_assoc, div_self h0, mul_one]⟩

end OSR.Rubi
