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

/-- RUBI 3.2.1 #7, off the branch cuts. -/
theorem rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction_holds_complex : rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.2.mono fun v h => left_ne_zero_of_mul (K.ne_zero _ _ h)
      have hv := hF.1.1.1.mono fun v h => ne_zero_of_or K h
      simp [rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction, evalWithPowers, DefinedWithPowers, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hu.mono fun v h => .inl ⟨hcs.2.2.2.1, h⟩, hasNonzeroDerivativeNear_scaled_reciprocal_linear hcs.2.2.1 hcs.2.2.2.1 (r := env "a" * env "d" + -(env "b" * env "c")) (fun h => hcs.1 (by linear_combination -h)) hu⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have A' := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hq, hb, hd, hn⟩ := hcs
    have hr : a * d + -(b * c) ≠ 0 := fun h => h0 (by linear_combination -h)
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1.1
    have hf := ne_zero_of_or K h.1.2
    have hY : f + g * t = g * b⁻¹ * (a + b * t) := linear_eq_const_mul_linear_of_proportional t hb hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.1.2 h.1.1.2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [linear_logDeriv_sub_eq_div_product hu hv]
        ring)
    have hl := L.ln _ (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨.inl ⟨hd, left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)⟩, (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)⟩, .inl ⟨left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2), ne_zero_of_or K h.1.1.1.1⟩⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl ⟨hd, left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)⟩, (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)⟩, h.1.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_reciprocal_linear_mul_add_integral (g := g) hu hd hr hl hV hΦ) (fun v => by ring) ?_
    rw [hY]
    congr 1
    field_simp

/-- RUBI 3.2.1 #7, with `ln |·|` over ℝ. -/
theorem rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm_holds_real : rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A' := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_02_01Rule008LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hq, hb, hd⟩ := hcs
    have hr : a * d + -(b * c) ≠ 0 := fun h => h0 (by linear_combination -h)
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1
    have hf := ne_zero_of_or K h.2
    have hY : f + g * t = g * b⁻¹ * (a + b * t) := linear_eq_const_mul_linear_of_proportional t hb hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.2 h.1.2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [linear_logDeriv_sub_eq_div_product hu hv]
        ring)
    have hl := Real.hasDerivAt_log (mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd hu)))
    refine ⟨hF.mono fun v h => ⟨⟨.inl ⟨hd, left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)⟩, mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2))))⟩, .inl ⟨left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2), ne_zero_of_or K h.1.1.1⟩⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl ⟨hd, left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)⟩, mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd (left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2))))⟩, h.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_reciprocal_linear_mul_add_integral (g := g) hu hd hr hl hV hΦ) (fun v => by ring) ?_
    rw [hY]
    congr 1
    field_simp⟩

/-- RUBI 3.2.1 #8, off the branch cuts. -/
theorem rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction_holds_complex : rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.1.mono fun v h => K.ne_zero _ _ h
      have hv := hF.1.1.2.mono fun v h => K.ne_zero _ _ h
      rcases List.mem_cons.1 he with rfl | he
      · simp [rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction, evalWithPowers, DefinedWithPowers, K.pow_neg_one, -mul_inv_rev]
        exact ⟨hu.mono fun v h => .inl ⟨hcs.2.2.2.2.1, h⟩, hasNonzeroDerivativeNear_scaled_reciprocal_linear hcs.2.2.2.1 hcs.2.2.2.2.1 (r := env "a" * env "d" + -(env "b" * env "c")) (fun h => hcs.2.1 (by linear_combination -h)) hu⟩
      obtain rfl := List.mem_singleton.1 he
      simp [rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction, evalWithPowers, DefinedWithPowers, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hF.1.1, hasNonzeroDerivativeNear_opposite_powers_of_linear hcs.2.1 hcs.2.2.2.2.2 hcs.1 (((hF.1.1.1.and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have A' := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hq, hb, hd, hn⟩ := hcs
    have hr : a * d + -(b * c) ≠ 0 := fun h => h0 (by linear_combination -h)
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hY : f + g * t = g * b⁻¹ * (a + b * t) := linear_eq_const_mul_linear_of_proportional t hb hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hE := (pow_eq_inv_pow_of_add_eq_zero A' hmn h.1.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).1.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).1.2.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [linear_logDeriv_sub_eq_div_product hu hv]
        ring)
    have hl := L.ln _ (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨.inl ⟨hd, K.ne_zero _ _ h.1.1.1.1⟩, (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)⟩, .inl ⟨K.ne_zero _ _ h.1.1.1.1, K.ne_zero _ _ h.1.1.1.2⟩⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl ⟨hd, K.ne_zero _ _ h.1.1.1.1⟩, (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)⟩, ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_reciprocal_linear_mul_add_integral (g := g) hu hd hr hl hV hΦ) (fun v => by ring) ?_
    rw [hY, hE]
    congr 1
    field_simp

/-- RUBI 3.2.1 #8, with `ln |·|` over ℝ. -/
theorem rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReductionRealForm_holds_real : rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A' := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_02_01Rule009LinearInLogOfTwoLinearPowersOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hq, hb, hd⟩ := hcs
    have hr : a * d + -(b * c) ≠ 0 := fun h => h0 (by linear_combination -h)
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.2
    have hf := ne_zero_of_or K h.2
    have hY : f + g * t = g * b⁻¹ * (a + b * t) := linear_eq_const_mul_linear_of_proportional t hb hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hE := (pow_eq_inv_pow_of_add_eq_zero A' hmn h.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).1.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).1.2.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [linear_logDeriv_sub_eq_div_product hu hv]
        ring)
    have hl := Real.hasDerivAt_log (mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd hu)))
    refine ⟨hF.mono fun v h => ⟨⟨.inl ⟨hd, K.ne_zero _ _ h.1.1.1⟩, mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd (K.ne_zero _ _ h.1.1.1)))⟩, .inl ⟨K.ne_zero _ _ h.1.1.1, K.ne_zero _ _ h.1.1.2⟩⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl ⟨hd, K.ne_zero _ _ h.1.1.1⟩, mul_ne_zero hr (inv_ne_zero (mul_ne_zero hd (K.ne_zero _ _ h.1.1.1)))⟩, ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_reciprocal_linear_mul_add_integral (g := g) hu hd hr hl hV hΦ) (fun v => by ring) ?_
    rw [hY, hE]
    congr 1
    field_simp⟩

/-- RUBI 3.2.1 #9, off the branch cuts. -/
theorem rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction_holds_complex : rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.2.mono fun v h => left_ne_zero_of_mul (K.ne_zero _ _ h)
      have hv := hF.1.1.1.mono fun v h => ne_zero_of_or K h
      simp [rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction, evalWithPowers, DefinedWithPowers, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hv.mono fun v h => .inl ⟨hcs.2.2.1, h⟩, hasNonzeroDerivativeNear_scaled_reciprocal_linear hcs.2.2.2.1 hcs.2.2.1 hcs.1 hv⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have A' := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hq, hb, hd, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1.1
    have hf := ne_zero_of_or K h.1.2
    have hY : f + g * t = g * d⁻¹ * (c + d * t) := linear_eq_const_mul_linear_of_proportional t hd hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.1.2 h.1.1.2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [linear_logDeriv_sub_eq_div_product hu hv]
        ring)
    have hl := L.ln _ (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨.inl ⟨hb, ne_zero_of_or K h.1.1.1.1⟩, (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)⟩, .inl ⟨left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.1.2), ne_zero_of_or K h.1.1.1.1⟩⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl ⟨hb, ne_zero_of_or K h.1.1.1.1⟩, (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)⟩, h.1.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_reciprocal_linear_mul_add_integral (g := g) hv hb h0 hl hV hΦ) (fun v => by ring) ?_
    rw [hY]
    congr 1
    field_simp

/-- RUBI 3.2.1 #9, with `ln |·|` over ℝ. -/
theorem rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm_holds_real : rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A' := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_02_01Rule010LinearInLogOfPowerOfQuotientOfLinearByLinearOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n at *
    obtain ⟨h0, hq, hb, hd⟩ := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2)
    have hv : c + d * t ≠ 0 := ne_zero_of_or K h.1.1.1
    have hf := ne_zero_of_or K h.2
    have hY : f + g * t = g * d⁻¹ * (c + d * t) := linear_eq_const_mul_linear_of_proportional t hd hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hV := (((deriv_ln_ratio K L hu hv h.1.1.2 h.1.2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [linear_logDeriv_sub_eq_div_product hu hv]
        ring)
    have hl := Real.hasDerivAt_log (mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb hv)))
    refine ⟨hF.mono fun v h => ⟨⟨.inl ⟨hb, ne_zero_of_or K h.1.1.1⟩, mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb (ne_zero_of_or K h.1.1.1)))⟩, .inl ⟨left_ne_zero_of_mul (K.ne_zero _ _ h.1.1.2), ne_zero_of_or K h.1.1.1⟩⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl ⟨hb, ne_zero_of_or K h.1.1.1⟩, mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb (ne_zero_of_or K h.1.1.1)))⟩, h.1⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_reciprocal_linear_mul_add_integral (g := g) hv hb h0 hl hV hΦ) (fun v => by ring) ?_
    rw [hY]
    congr 1
    field_simp⟩

/-- RUBI 3.2.1 #10, off the branch cuts. -/
theorem rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction_holds_complex : rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      have K := PowerDerivativeLaws.complexWithHeads E
      simp [rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hcs hF
      have hu := hF.1.1.1.mono fun v h => K.ne_zero _ _ h
      have hv := hF.1.1.2.mono fun v h => K.ne_zero _ _ h
      rcases List.mem_cons.1 he with rfl | he
      · simp [rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction, evalWithPowers, DefinedWithPowers, K.pow_neg_one, -mul_inv_rev]
        exact ⟨hv.mono fun v h => .inl ⟨hcs.2.2.2.1, h⟩, hasNonzeroDerivativeNear_scaled_reciprocal_linear hcs.2.2.2.2.1 hcs.2.2.2.1 hcs.2.1 hv⟩
      obtain rfl := List.mem_singleton.1 he
      simp [rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction, evalWithPowers, DefinedWithPowers, K.pow_neg_one, -mul_inv_rev]
      exact ⟨hF.1.1, hasNonzeroDerivativeNear_opposite_powers_of_linear hcs.2.1 hcs.2.2.2.2.2 hcs.1 (((hF.1.1.1.and hF.1.1.2).and hF.1.2).mono fun _ h => h)⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have A' := (InterpretationLaws.complex_away_from_log_cut E).alg
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hq, hb, hd, hn⟩ := hcs
    have h := (hF.and hD).self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.1.2
    have hf := ne_zero_of_or K h.1.2
    have hY : f + g * t = g * d⁻¹ * (c + d * t) := linear_eq_const_mul_linear_of_proportional t hd hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hE := (pow_eq_inv_pow_of_add_eq_zero A' hmn h.1.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).1.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).1.2.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [linear_logDeriv_sub_eq_div_product hu hv]
        ring)
    have hl := L.ln _ (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨.inl ⟨hb, K.ne_zero _ _ h.1.1.1.2⟩, (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)⟩, .inl ⟨K.ne_zero _ _ h.1.1.1.1, K.ne_zero _ _ h.1.1.1.2⟩⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl ⟨hb, K.ne_zero _ _ h.1.1.1.2⟩, (show (complexAwayFromLogCut E).lnDefined _ from h.2.1)⟩, ln_quotient_defined_of_opposite_exponents A' hmn h.1.1.1 h.1.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_reciprocal_linear_mul_add_integral (g := g) hv hb h0 hl hV hΦ) (fun v => by ring) ?_
    rw [hY, hE]
    congr 1
    field_simp

/-- RUBI 3.2.1 #10, with `ln |·|` over ℝ. -/
theorem rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReductionRealForm_holds_real : rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have A' := PowerAlgebraLaws.real_with_heads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_02_01Rule011LinearInLogOfTwoLinearPowersOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    have hmn := hcs.1
    generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "n" = n, env "mn" = m at *
    obtain ⟨-, h0, hq, hb, hd⟩ := hcs
    have h := hF.self_of_nhds
    have hu : a + b * t ≠ 0 := K.ne_zero _ _ h.1.1.1
    have hv : c + d * t ≠ 0 := K.ne_zero _ _ h.1.1.2
    have hf := ne_zero_of_or K h.2
    have hY : f + g * t = g * d⁻¹ * (c + d * t) := linear_eq_const_mul_linear_of_proportional t hd hq
    have hg : g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (hY ▸ hf))
    have hE := (pow_eq_inv_pow_of_add_eq_zero A' hmn h.1.1.2).2
    have hV := (((deriv_ln_quotient K A' L (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).1.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).1.2.1 (ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2).2).const_mul B).const_add A).congr_deriv
      (show _ = B * n * (b * c + -(a * d)) * ((a + b * t) * (c + d * t))⁻¹ by
        rw [linear_logDeriv_sub_eq_div_product hu hv]
        ring)
    have hl := Real.hasDerivAt_log (mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb hv)))
    refine ⟨hF.mono fun v h => ⟨⟨.inl ⟨hb, K.ne_zero _ _ h.1.1.2⟩, mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb (K.ne_zero _ _ h.1.1.2)))⟩, .inl ⟨K.ne_zero _ _ h.1.1.1, K.ne_zero _ _ h.1.1.2⟩⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl ⟨hb, K.ne_zero _ _ h.1.1.2⟩, mul_ne_zero h0 (inv_ne_zero (mul_ne_zero hb (K.ne_zero _ _ h.1.1.2)))⟩, ln_quotient_defined_of_opposite_exponents A' hmn h.1.1 h.1.2⟩, .inl hg⟩, ?_⟩⟩
    refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_reciprocal_linear_mul_add_integral (g := g) hv hb h0 hl hV hΦ) (fun v => by ring) ?_
    rw [hY, hE]
    congr 1
    field_simp⟩

end OSR.Rubi
