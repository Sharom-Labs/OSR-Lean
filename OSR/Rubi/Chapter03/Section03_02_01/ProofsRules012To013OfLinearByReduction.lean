module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules008To013
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.LogarithmRatios

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.1: integration by parts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.2.1 #11, off the branch cuts. -/
theorem rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopy_holds_complex : rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopy.HoldsForAllExponentsWithHeads rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopy.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have A' := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hg, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1.1
    have hf := ne_zero_of_or K h.1.2
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.1.2 h.1.1.2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := L.ln _ (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), .inl (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2))⟩, (hF.and hD).mono fun v h => ⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), .inl (ne_zero_of_or K h.1.1.1.1)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), h.1.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_linear_mul_add_two_integrals hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rfl

/-- RUBI 3.2.1 #11, with `ln |·|` over ℝ. -/
theorem rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopyRealForm_holds_real : rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopyRealForm.HoldsForAllExponentsWithHeads rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopyRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopyRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A' := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionListCopyRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    have hg := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1
    have hf := ne_zero_of_or K h.2
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.2 h.1.2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2))⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (ne_zero_of_or K h.1.1.1)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_linear_mul_add_two_integrals hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rfl⟩

/-- Rubi 4.17.3.0, 3.2.1 #12, off the branch cuts. -/
theorem rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction_holds_complex : rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_moves (by decide)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have A' := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hg, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1.1
    have hf := ne_zero_of_or K h.1.2
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.1.2 h.1.1.2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := L.ln _ (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), .inl (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2))⟩, (hF.and hD).mono fun v h => ⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), .inl (ne_zero_of_or K h.1.1.1.1)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), h.1.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_linear_mul_add_two_integrals hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rfl

/-- Rubi 4.17.3.0, 3.2.1 #12, with `ln |·|` over ℝ. -/
theorem rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm_holds_real : rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A' := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_02_01Rule012LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    have hg := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1
    have hf := ne_zero_of_or K h.2
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.2 h.1.2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2))⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (ne_zero_of_or K h.1.1.1)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_linear_mul_add_two_integrals hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rfl⟩

/-- RUBI 3.2.1 #12, off the branch cuts. -/
theorem rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopy_holds_complex : rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopy.HoldsForAllExponentsWithHeads rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopy.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopy.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.1.mono fun v h => K.ne_zero _ _ h
      have hv := hF.1.1.2.mono fun v h => K.ne_zero _ _ h
      rcases List.mem_cons.1 he with rfl | he
      · simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopy, evalWithPowers, DefinedWithPowers]
        exact ((HasNonzeroDerivativeNear.var t).const_mul hcs.2.2.1).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopy, evalWithPowers, DefinedWithPowers, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hF.1.1, hasNonzeroDerivativeNear_opposite_powers_of_linear hcs.2.1 hcs.2.2.2 hcs.1 (((hF.1.1.1.and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have A' := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hg, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hE := (pow_eq_inv_pow_of_add_eq_zero A' hmn h.1.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).1.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).1.2.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := L.ln _ (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), .inl (K.ne_zero _ _ h.1.1.1.1)⟩, (hF.and hD).mono fun v h => ⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), .inl (K.ne_zero _ _ h.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_linear_mul_add_two_integrals hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rw [hE]

/-- RUBI 3.2.1 #12, with `ln |·|` over ℝ. -/
theorem rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopyRealForm_holds_real : rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopyRealForm.HoldsForAllExponentsWithHeads rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopyRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopyRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A' := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionListCopyRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, hg⟩ := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.2
    have hf := ne_zero_of_or K h.2
    have hE := (pow_eq_inv_pow_of_add_eq_zero A' hmn h.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).1.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).1.2.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.1)⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_linear_mul_add_two_integrals hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rw [hE]⟩

/-- Rubi 4.17.3.0, 3.2.1 #13, off the branch cuts. -/
theorem rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction_holds_complex : rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.1.mono fun v h => K.ne_zero _ _ h
      have hv := hF.1.1.2.mono fun v h => K.ne_zero _ _ h
      rcases List.mem_cons.1 he with rfl | he
      · simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction, evalWithPowers, DefinedWithPowers]
        exact ((HasNonzeroDerivativeNear.var t).const_mul hcs.2.2.1).const_add _
      obtain rfl := List.mem_singleton.1 he
      simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction, evalWithPowers, DefinedWithPowers, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hF.1.1, hasNonzeroDerivativeNear_opposite_powers_of_linear hcs.2.1 hcs.2.2.2 hcs.1 (((hF.1.1.1.and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have A' := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hg, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hE := (pow_eq_inv_pow_of_add_eq_zero A' hmn h.1.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).1.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).1.2.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := L.ln _ (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)
    refine ⟨⟨(hF.and hD).mono fun v h => ⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), .inl (K.ne_zero _ _ h.1.1.1.1)⟩, (hF.and hD).mono fun v h => ⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), .inl (K.ne_zero _ _ h.1.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨(hF.and hD).mono fun v h => ⟨⟨(show (complexAwayFromLogCut E).lnDefined _ from h.2.1), ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_linear_mul_add_two_integrals hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rw [hE]

/-- Rubi 4.17.3.0, 3.2.1 #13, with `ln |·|` over ℝ. -/
theorem rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionRealForm_holds_real : rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A' := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_02_01Rule013LinearInLogOfTwoLinearPowersOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, hg⟩ := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.2
    have hf := ne_zero_of_or K h.2
    have hE := (pow_eq_inv_pow_of_add_eq_zero A' hmn h.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).1.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).1.2.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = -(-(b * B * n) * (a + b * t)⁻¹ + B * d * n * (c + d * t)⁻¹) by ring)
    have hl := Real.hasDerivAt_log hf
    refine ⟨⟨hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.1)⟩, hF.mono fun v h => ⟨ne_zero_of_or K h.2, .inl (K.ne_zero _ _ h.1.1.2)⟩⟩,
      fun Φ h₁ h₂ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_linear_mul_add_two_integrals hg hf hl hV h₁ h₂) (fun v => by ring) ?_
    rw [hE]⟩

end OSR.Rubi
