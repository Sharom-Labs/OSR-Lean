module

public import OSR.Toolkit.AbsoluteRatios
public import OSR.Toolkit.SubstitutionValues
public import OSR.Rubi.C4.S4_3_7.StatedAbsoluteFactors
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.3.7: substitutions with absolute values in the factor -/

namespace OSR.Rubi.S4_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule11_real_form_v2fractional_real : CRule.HoldsFX rule11_real_form.heads rule11_real_form .real := by
  refine ⟨by simp [Supported, rule11_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.subst_value_near openMaps_real (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz ⊢
  slope_values [rule11_real_form] at hc h0 hz ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.cot_eq, L.fn.csc_eq, L.fn.tan_eq, L.fn.sec_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (Interp.real.withExt E).cos (e + f * t) ≠ 0 := by tauto
  obtain ⟨K, hK⟩ := scaled_power_near (u := fun x => d * (Interp.real.withExt E).sin (e + f * x)) (w := fun x => (Interp.real.withExt E).sin (e + f * x)) (κ := d) (p := m) (t := t)
    cS (.of_forall fun x => rfl) (by tauto)
  refine ⟨((Interp.real.withExt E).ext.fn "ff" [e, f]) * K * f⁻¹, ((cC.eventually_ne c0').and hK).mono fun x ⟨c0, s0, e1⟩ hF => ?_⟩
  have g1 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have q := L.fn.sq (e + f * x)
  beta_reduce at c0 s0 e1
  generalize (Interp.real.withExt E).sin (e + f * x) = S at *
  generalize (Interp.real.withExt E).cos (e + f * x) = C at *
  obtain ⟨⟨hd0, hφ⟩, f0⟩ := hc
  generalize ((Interp.real.withExt E).ext.fn "ff" [e, f]) = φ at *
  have z1 : φ * (S * C⁻¹ * φ⁻¹) = S * C⁻¹ := by field_simp
  have z2 : a + b * φ ^ 2 * (S * C⁻¹ * φ⁻¹) ^ 2 = a + b * (S * C⁻¹) ^ 2 := by field_simp
  have z4 : 1 + (S * C⁻¹) ^ 2 = C⁻¹ ^ 2 := by field_simp; linear_combination q
  have z3 : 1 + φ ^ 2 * (S * C⁻¹ * φ⁻¹) ^ 2 = C⁻¹ ^ 2 := by rw [← z4]; field_simp
  have i0 := inv_ne_zero c0
  have w0 := mul_ne_zero s0 i0
  have C2 : 0 < C⁻¹ ^ 2 := sq_pos_of_ne_zero i0
  have C3 : ∀ q : ℝ, (C⁻¹ ^ 2) ^ q ≠ 0 := fun q => (Real.rpow_pos_of_pos C2 q).ne'
  have S3 := abs_rpow_ne w0 m
  have S4 := abs_rpow_ne s0 m
  have S5 := abs_rpow_ne i0 m
  have V := hF.2.2
  have D := hF.1
  have D' := D.imp_right And.right
  have d0 := left_ne_zero_of_mul (real_base_ne D)
  simp only [z1, z2, z3, z4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hd0, hφ, c0, g1, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · simp only [hd0, hφ, w0, s0, c0, V, C2, C3, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · simp only [hd0, hφ, c0, D, D', d0, C2, w0, s0, f0, S3, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · rw [e1, sq_rpow_half, abs_mul_rpow]
    generalize |C⁻¹| ^ m = W at *
    field_simp
  · rw [Real.rpow_add_one C2.ne']
    have C5 := C3 (m * 2⁻¹)
    generalize (d * S) ^ m = X
    generalize (a + b * (S * C⁻¹) ^ 2) ^ p = Y
    generalize (C⁻¹ ^ 2) ^ (m * 2⁻¹) = W at *
    generalize |S * C⁻¹| ^ m = Z at *
    field_simp
  · simp only [hφ, c0, f0, C2.ne', pow_eq_zero_iff, OfNat.ofNat_ne_zero, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]

end OSR.Rubi.S4_3_7
