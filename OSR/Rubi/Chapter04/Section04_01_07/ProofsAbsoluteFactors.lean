module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedAbsoluteFactors
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.7: substitutions with absolute values in the factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionRealForm.heads rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz ⊢
  slope_values [rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionRealForm] at hc h0 hz ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.cot_eq, L.fn.csc_eq, L.fn.tan_eq, L.fn.sec_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by tauto
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => d * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹)) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (κ := d) (p := m + 1) (t := t)
    (cS.mul (cC.inv₀ c0')) (.of_forall fun x => rfl) (by have := real_power_condition_add_int (u := d * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t))⁻¹)) (p := m) 1 (by tauto); simpa using this)
  refine ⟨((FieldInterpretation.real.withHeadInterpretation E).ext.fn "ff" [e, f]) * K * (d * f)⁻¹, ((cC.eventually_ne c0').and hK).mono fun x ⟨c0, w0, e1⟩ hF => ?_⟩
  have s0 := left_ne_zero_of_mul w0
  have g1 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have q := L.fn.sq (e + f * x)
  beta_reduce at c0 s0 e1
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
  obtain ⟨⟨hd0, hφ⟩, f0⟩ := hc
  generalize ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "ff" [e, f]) = φ at *
  have d0 : d ≠ 0 := left_ne_zero_of_mul (base_ne_zero_of_rpow_defined hF.1.2)
  have T0 := base_ne_zero_of_rpow_defined hF.1.2
  have h1 := real_power_condition_add_int 1 hF.1.2
  rw [Int.cast_one] at h1
  have h1' := h1.imp_right And.right
  have z1 : φ * (S * φ⁻¹) = S := by field_simp
  have z2 : a + b * φ ^ 2 * (S * φ⁻¹) ^ 2 = a + b * S ^ 2 := by field_simp
  have z3 : 1 + -1 * (φ ^ 2 * (S * φ⁻¹) ^ 2) = C ^ 2 := by field_simp; linear_combination -q
  have C2 : 0 < C ^ 2 := sq_pos_of_ne_zero c0
  have C3 : (C ^ 2) ^ ((m + 1) * 2⁻¹) ≠ 0 := (Real.rpow_pos_of_pos C2 _).ne'
  have S3 := abs_rpow_ne s0 (m + 1)
  have C4 := abs_rpow_ne c0 (m + 1)
  have V := hF.2
  have V' := V.imp_right And.right
  simp only [z1, z2, z3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hd0, hφ, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · simp only [hd0, hφ, s0, V, C2, C3, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · simp only [hd0, hφ, c0, h1, h1', C2, s0, d0, f0, S3, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · rw [e1, sq_rpow_half, abs_mul_rpow, abs_inv_rpow]
    field_simp
  · rw [Real.rpow_add_one T0]
    generalize (d * (S * C⁻¹)) ^ m = X
    generalize (a + b * S ^ 2) ^ p = Y
    generalize (C ^ 2) ^ ((m + 1) * 2⁻¹) = W at *
    generalize |S| ^ (m + 1) = Z at *
    field_simp
  · simp only [hφ, c0, f0, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]

end OSR.Rubi
