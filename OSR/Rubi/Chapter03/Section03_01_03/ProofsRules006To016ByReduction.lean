module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules006To018
public import OSR.Toolkit.EllipticRoot
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: integration by parts with a logarithm -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0, 3.1.3 #7, off the branch cuts. -/
theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction_holds_complex : rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction.heads])
    (fun _ _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads _).pow_neg_one] at hcs ⊢
      exact ⟨.inl hcs.2.2.1, ((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero hcs.2.2.2 (inv_ne_zero hcs.2.2.1))
        |>.const_add 1).congr fun v => by ring⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    obtain ⟨hc, hn, hd, he⟩ := hcs
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl hd, h.2.1⟩, h.1.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1.1)⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl hd, h.2.1⟩, h.1.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2
      have ht := K.ne_zero _ _ h.1.1.1.1
      have hY : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * d⁻¹) t :=
        ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have hl := L.ln _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      have h1 : 1 + e * t * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      have h2 : e⁻¹ * (e * d⁻¹ / (1 + e * t * d⁻¹)) = (d + e * t)⁻¹ := by field_simp
      rw [← mul_assoc, h2, mul_comm]

/-- Rubi 4.17.3.0, 3.1.3 #7, with `ln|·|` over ℝ. -/
theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealForm_holds_real : rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    obtain ⟨hc, hn, hd, he⟩ := hcs
    have hy : ∀ v : ℝ, d + e * v ≠ 0 → 1 + e * v * d⁻¹ ≠ 0 := fun v h h2 => h (by
      field_simp at h2
      linear_combination h2)
    refine ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hy _ (ne_zero_of_or K h.2)⟩, h.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1)⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hy _ (ne_zero_of_or K h.2)⟩, h.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2
      have ht := K.ne_zero _ _ h.1.1.1
      have hY : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * d⁻¹) t :=
        ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have hl := Real.hasDerivAt_log (hy _ h0)
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      have h1 : 1 + e * t * d⁻¹ ≠ 0 := hy _ h0
      have h2 : e⁻¹ * (e * d⁻¹ / (1 + e * t * d⁻¹)) = (d + e * t)⁻¹ := by field_simp
      rw [← mul_assoc, h2, mul_comm]⟩

/-- RUBI 3.1.3 #4, off the branch cuts. -/
theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopy_holds_complex : rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopy.HoldsForAllExponentsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopy.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_cons_of_varying (by decide) fun env hcs t hF => by
      simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads _).pow_neg_one] at hcs ⊢
      exact ⟨.inl hcs.2.2.1, ((HasNonzeroDerivativeNear.var t).const_mul (mul_ne_zero hcs.2.2.2 (inv_ne_zero hcs.2.2.1))
        |>.const_add 1).congr fun v => by ring⟩) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    obtain ⟨hc, hn, hd, he⟩ := hcs
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl hd, h.2.1⟩, h.1.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1.1)⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨⟨.inl hd, h.2.1⟩, h.1.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2
      have ht := K.ne_zero _ _ h.1.1.1.1
      have hY : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * d⁻¹) t :=
        ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have hl := L.ln _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      have h1 : 1 + e * t * d⁻¹ ≠ 0 := L.ln_ne _ h.2.1
      have h2 : e⁻¹ * (e * d⁻¹ / (1 + e * t * d⁻¹)) = (d + e * t)⁻¹ := by field_simp
      rw [← mul_assoc, h2, mul_comm]

/-- RUBI 3.1.3 #4, with `ln|·|` over ℝ. -/
theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealForm_holds_real : rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealForm.HoldsForAllExponentsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    obtain ⟨hc, hn, hd, he⟩ := hcs
    have hy : ∀ v : ℝ, d + e * v ≠ 0 → 1 + e * v * d⁻¹ ≠ 0 := fun v h h2 => h (by
      field_simp at h2
      linear_combination h2)
    refine ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hy _ (ne_zero_of_or K h.2)⟩, h.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1)⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨.inl hd, hy _ (ne_zero_of_or K h.2)⟩, h.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2
      have ht := K.ne_zero _ _ h.1.1.1
      have hY : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * d⁻¹) t :=
        ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1).congr_deriv (by ring)
      have hl := Real.hasDerivAt_log (hy _ h0)
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      have h1 : 1 + e * t * d⁻¹ ≠ 0 := hy _ h0
      have h2 : e⁻¹ * (e * d⁻¹ / (1 + e * t * d⁻¹)) = (d + e * t)⁻¹ := by field_simp
      rw [← mul_assoc, h2, mul_comm]⟩

/-- RUBI 3.1.3 #3, off the branch cut of `ln(d + e x)`. -/
theorem rubi03_01_03Rule006LinearInLogOverLinearReduction_holds_complex : rubi03_01_03Rule006LinearInLogOverLinearReduction.HoldsForAllExponentsWithHeads rubi03_01_03Rule006LinearInLogOverLinearReduction.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule006LinearInLogOverLinearReduction.heads], fun E _ => ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      simp only [rubi03_01_03Rule006LinearInLogOverLinearReduction, List.mem_singleton] at he
      subst he
      have hk : ¬env "e" = 0 := by
        have := hcs _ (List.mem_singleton_self _)
        intro h
        simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h] at this
        exact (PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ this.1 rfl
      exact ⟨.of_forall fun v => by simp [DefinedWithPowers], ((HasNonzeroDerivativeNear.var t).const_mul hk).const_add (env "d")⟩,
    reductionHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => by
    have K := PowerDerivativeLaws.complexWithHeads E
    simp [rubi03_01_03Rule006LinearInLogOverLinearReduction, CalculusRule.awayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and,
      -mul_inv_rev, -neg_mul] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨he, hk⟩ := hcs
    have he := ne_zero_of_or K he
    have hk0 : -1 * c * d * e⁻¹ ≠ 0 := (EllipticRadicandLaws.complex E).pos _ hk |>.2
    have hd : d ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hk0)
    have hx : ∀ v : ℂ, c * v ≠ 0 → -1 * e * v * d⁻¹ ≠ 0 := fun v h => by
      simp [he, hd, right_ne_zero_of_mul h]
    refine ⟨hF.mono fun v h => ⟨⟨.inl hd, hx v h.1.1⟩, h.1.2⟩, fun Φ hΦ =>
      ⟨hF.mono fun v h => ⟨⟨⟨.inl he, hk0⟩, ne_zero_of_or K h.1.2⟩, .inl he⟩, ?_⟩⟩
    have h := hF.self_of_nhds
    have h0 := ne_zero_of_or K h.1.2
    have hY : HasDerivAt (fun v => d + e * v) e t :=
      (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
    have hm := ln_pos_mul_complex E _ _ hk (hx t h.1.1)
    rw [show -1 * c * d * e⁻¹ * (-1 * e * t * d⁻¹) = c * t by field_simp] at hm
    refine hasDerivAt_congr_of_forall_eq ((((Complex.hasDerivAt_log h.2).comp t hY).const_mul
      ((a + b * (FieldInterpretation.complex.withHeadInterpretation E).ln (-1 * c * d * e⁻¹)) * e⁻¹)).add (hΦ.const_mul b))
      (fun v => by
        change _ = _ * Complex.log (d + e * v) + _
        change _ * Complex.log (d + e * v) * _ + _ = _
        ring) ?_
    rw [hm]
    field_simp
    ring⟩⟩

/-- RUBI 3.1.3 #3 with `ln|·|`, over ℝ. -/
theorem rubi03_01_03Rule006LinearInLogOverLinearReductionRealForm_holds_real : rubi03_01_03Rule006LinearInLogOverLinearReductionRealForm.HoldsForAllExponentsWithHeads rubi03_01_03Rule006LinearInLogOverLinearReductionRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule006LinearInLogOverLinearReductionRealForm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_03Rule006LinearInLogOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev, -neg_mul] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨hc, hd, he⟩ := hcs
    have hk : -1 * c * d * e⁻¹ ≠ 0 := by simp [hc, hd, he]
    have hx : ∀ v : ℝ, (FieldInterpretation.real.withHeadInterpretation E).lnDefined (c * v) → -1 * e * v * d⁻¹ ≠ 0 := fun v h => by
      simp [he, hd, right_ne_zero_of_mul (L.ln_ne _ h)]
    refine ⟨hF.mono fun v h => ⟨⟨.inl hd, hx v h.1⟩, h.2⟩, fun Φ hΦ =>
      ⟨hF.mono fun v h => ⟨⟨⟨.inl he, hk⟩, ne_zero_of_or K h.2⟩, .inl he⟩, ?_⟩⟩
    have h := hF.self_of_nhds
    have h0 := ne_zero_of_or K h.2
    have hY : HasDerivAt (fun v => d + e * v) e t :=
      (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
    have hm : Real.log (c * t) = Real.log (-1 * c * d * e⁻¹) + Real.log (-1 * e * t * d⁻¹) := by
      rw [← Real.log_mul hk (hx t h.1)]
      congr 1
      field_simp
    refine ((((((Real.hasDerivAt_log h0).comp t hY)).const_mul (a + b * Real.log (-1 * c * d * e⁻¹))).mul_const
      e⁻¹).add (hΦ.const_mul b)).congr_deriv ?_
    change _ = (a + b * Real.log (c * t)) * (d + e * t)⁻¹
    rw [hm]
    field_simp
    ring⟩

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 3.1.3 #11, where the logarithm of the integrand is differentiable. -/
theorem rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_of_laws (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (Q : InverseFunctionDerivativeLaws I) (R : EllipticRadicandLaws I P)
    (h1 : ∀ u, I.rootDefined (1 + u ^ 2) 2 → 1 + u ^ 2 ≠ 0 → I.fnDefined .arcsinh u) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.conditions rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.body rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.result rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev,
    -neg_mul] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨hd, he, he0, hc, hn⟩ := hcs
  obtain ⟨hrd, hd0⟩ := R.pos _ hd
  have hD := R.root_ne_zero hrd hd0
  have hE := R.root_ne_zero he he0
  have hsd := R.sq _ hrd
  have hse := R.sq _ he
  generalize hDD : I.root d 2 = D at *
  generalize hEE : I.root e 2 = E' at *
  have hw : ∀ v, d * (1 + (E' * v * D⁻¹) ^ 2) = d + e * v ^ 2 := fun v => by
    rw [← hsd]
    field_simp
    linear_combination v ^ 2 * hse
  have key : ∀ v, I.rootDefined (d + e * v ^ 2) 2 → I.root (d + e * v ^ 2) 2 ≠ 0 →
      I.fnDefined .arcsinh (E' * v * D⁻¹) ∧ 1 + (E' * v * D⁻¹) ^ 2 ≠ 0 ∧
        I.root (d + e * v ^ 2) 2 = D * I.root (1 + (E' * v * D⁻¹) ^ 2) 2 := fun v h h' => by
    rw [← hw v] at h h' ⊢
    obtain ⟨h2, h3⟩ := R.mul _ _ hd h
    rw [hDD] at h3
    have h4 : 1 + (E' * v * D⁻¹) ^ 2 ≠ 0 := fun h0 => h' (by
      have := R.sq _ h
      rw [h0, mul_zero] at this ⊢
      exact pow_eq_zero_iff two_ne_zero |>.1 this)
    exact ⟨h1 _ h2 h4, h4, h3⟩
  refine ⟨hF.mono fun v h => ⟨⟨⟨he, hrd, .inl hD⟩, (key v h.2.1 (ne_zero_of_or K h.2.2)).1⟩,
    .inl (K.ne_zero _ _ h.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨⟨he, hrd, .inl hD⟩,
      (key v h.2.1 (ne_zero_of_or K h.2.2)).1⟩, h.1⟩, he, .inl hE⟩, ?_⟩⟩
  have h := hF.self_of_nhds
  have ht := K.ne_zero _ _ h.1.1
  obtain ⟨h2, h3, h4⟩ := key t h.2.1 (ne_zero_of_or K h.2.2)
  have hu : HasDerivAt (fun v => E' * v * D⁻¹) (E' * D⁻¹) t :=
    (((hasDerivAt_id' t).const_mul E').mul_const D⁻¹).congr_deriv (by ring)
  refine hasDerivAt_congr_of_forall_eq (hasDerivAt_product_add_remaining_integral (A := E'⁻¹) (B := -(b * n * E'⁻¹)) (W := t⁻¹)
    ((Q.arcsinh _ h2).comp t hu) (deriv_add_ln_pow K L a b h.1.1 h.1.2) hΦ (by ring))
    (fun v => by simp only [Function.comp]; ring) ?_
  rw [h4]
  field_simp

/-- RUBI 3.1.3 #12, where the logarithm of the integrand is differentiable. -/
theorem rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_of_laws (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) (Q : InverseFunctionDerivativeLaws I) (R : EllipticRadicandLaws I P)
    (h1 : ∀ u, I.rootDefined (1 - u ^ 2) 2 → 1 - u ^ 2 ≠ 0 → I.fnDefined .arcsin u) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.conditions rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.body rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.result rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev,
    -neg_mul] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨hd, he, he0, hc, hn⟩ := hcs
  obtain ⟨hrd, hd0⟩ := R.pos _ hd
  have hD := R.root_ne_zero hrd hd0
  have hE := R.root_ne_zero he (by simpa using he0)
  have hsd := R.sq _ hrd
  have hse := R.sq _ he
  generalize hDD : I.root d 2 = D at *
  generalize hEE : I.root (-1 * e) 2 = E' at *
  have hw : ∀ v, d * (1 - (E' * v * D⁻¹) ^ 2) = d + e * v ^ 2 := fun v => by
    rw [← hsd]
    field_simp
    linear_combination -v ^ 2 * hse
  have key : ∀ v, I.rootDefined (d + e * v ^ 2) 2 → I.root (d + e * v ^ 2) 2 ≠ 0 →
      I.fnDefined .arcsin (E' * v * D⁻¹) ∧ 1 - (E' * v * D⁻¹) ^ 2 ≠ 0 ∧
        I.root (d + e * v ^ 2) 2 = D * I.root (1 - (E' * v * D⁻¹) ^ 2) 2 := fun v h h' => by
    rw [← hw v] at h h' ⊢
    obtain ⟨h2, h3⟩ := R.mul _ _ hd h
    rw [hDD] at h3
    have h4 : 1 - (E' * v * D⁻¹) ^ 2 ≠ 0 := fun h0 => h' (by
      have := R.sq _ h
      rw [h0, mul_zero] at this ⊢
      exact pow_eq_zero_iff two_ne_zero |>.1 this)
    exact ⟨h1 _ h2 h4, h4, h3⟩
  refine ⟨hF.mono fun v h => ⟨⟨⟨he, hrd, .inl hD⟩, (key v h.2.1 (ne_zero_of_or K h.2.2)).1⟩,
    .inl (K.ne_zero _ _ h.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨⟨⟨he, hrd, .inl hD⟩,
      (key v h.2.1 (ne_zero_of_or K h.2.2)).1⟩, h.1⟩, he, .inl hE⟩, ?_⟩⟩
  have h := hF.self_of_nhds
  have ht := K.ne_zero _ _ h.1.1
  obtain ⟨h2, h3, h4⟩ := key t h.2.1 (ne_zero_of_or K h.2.2)
  have hu : HasDerivAt (fun v => E' * v * D⁻¹) (E' * D⁻¹) t :=
    (((hasDerivAt_id' t).const_mul E').mul_const D⁻¹).congr_deriv (by ring)
  refine hasDerivAt_congr_of_forall_eq (hasDerivAt_product_add_remaining_integral (A := E'⁻¹) (B := -(b * n * E'⁻¹)) (W := t⁻¹)
    ((Q.arcsin _ h2 h3).comp t hu) (deriv_add_ln_pow K L a b h.1.1 h.1.2) hΦ (by ring))
    (fun v => by simp only [Function.comp]; ring) ?_
  rw [h4]
  field_simp

theorem rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_real : rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.HoldsForAllExponentsWithHeads rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (InverseFunctionDerivativeLaws.real_with_heads E) (EllipticRadicandLaws.real E) fun u h h0 => by
      exact trivial⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_off_all_cuts : rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.HoldsOffAllCutsWithHeads rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule015LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (EllipticRadicandLaws.complex_away_from_log_cut E)
      fun u h h0 => by
        have := (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1 ⟨h, h0⟩
        change _ ∈ Complex.slitPlane
        rwa [add_comm]

theorem rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_real : rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.HoldsForAllExponentsWithHeads rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    (InverseFunctionDerivativeLaws.real_with_heads E) (EllipticRadicandLaws.real E) fun u h h0 => by
      have h2 : |u| ≤ 1 := by simpa using h.2
      exact abs_le.1 h2⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_off_all_cuts : rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.HoldsOffAllCutsWithHeads rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction.heads]) (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule016LinearInLogOfXPowerOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (EllipticRadicandLaws.complex_away_from_log_cut E)
      fun u h h0 => by
        have := (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1 ⟨h, h0⟩
        change _ ∈ Complex.slitPlane
        exact this

end OSR.Rubi
