module

public import OSR.Toolkit.AbsoluteRatios
public import OSR.Toolkit.SubstitutionValues
public import OSR.Rubi.C4.S4_1_1_3.StatedAbsoluteFactors
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.LocallyConstantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.1.3: substitutions with absolute values in the factor -/

namespace OSR.Rubi.S4_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule15_real_form_v2fractional_real : CRule.HoldsFX rule15_real_form.heads rule15_real_form .real := by
  refine ⟨by simp [Supported, rule15_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.subst_value_near openMaps_real (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz ⊢
  slope_values [rule15_real_form] at hc h0 hz ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.cot_eq, L.fn.csc_eq, L.fn.tan_eq, L.fn.sec_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (Interp.real.withExt E).cos (e + f * t) ≠ 0 := by tauto
  obtain ⟨K, hK⟩ := scaled_power_near (u := fun x => g * ((Interp.real.withExt E).sin (e + f * x) * ((Interp.real.withExt E).cos (e + f * x))⁻¹)) (w := fun x => (Interp.real.withExt E).sin (e + f * x) * ((Interp.real.withExt E).cos (e + f * x))⁻¹) (κ := g) (p := p + 1) (t := t)
    (cS.mul (cC.inv₀ c0')) (.of_forall fun x => rfl) (by have := real_defined_add (u := g * ((Interp.real.withExt E).sin (e + f * t) * ((Interp.real.withExt E).cos (e + f * t))⁻¹)) (p := p) 1 (by tauto); simpa using this)
  refine ⟨K * (f * g)⁻¹, ((cC.eventually_ne c0').and hK).mono fun x ⟨c0, w0, e1⟩ hF => ?_⟩
  have s0 := left_ne_zero_of_mul w0
  have g1 := FnDeriv.tan L.fn (L.fn.tan_of _ c0) rfl
  have q := L.fn.sq (e + f * x)
  beta_reduce at c0 s0 e1
  generalize (Interp.real.withExt E).sin (e + f * x) = S at *
  generalize (Interp.real.withExt E).cos (e + f * x) = C at *
  obtain ⟨h2, f0⟩ := hc
  have u0 := real_base_ne hF.2
  have T0 := real_base_ne hF.1.2
  have g0 : g ≠ 0 := left_ne_zero_of_mul T0
  have b0 : b ≠ 0 := by
    rintro rfl
    exact u0 (by rw [pow_eq_zero_iff two_ne_zero |>.1 (show a ^ 2 = 0 by linear_combination h2)]; ring)
  have h1 := real_defined_add 1 hF.1.2
  rw [Int.cast_one] at h1
  have h1' := h1.imp_right And.right
  have pr : (a + -1 * (b * S)) * (a + b * S) = 1 * (b * C) ^ 2 := by linear_combination h2 - b ^ 2 * q
  have v0 : a + -1 * (b * S) ≠ 0 := left_ne_zero_of_mul (pr ▸ mul_ne_zero one_ne_zero (pow_ne_zero 2 (mul_ne_zero b0 c0)))
  have key := abs_mul_abs_rpow_half (p + 1) pr
  have U3 := abs_rpow_ne u0 ((p + 1) * 2⁻¹)
  have V3 := abs_rpow_ne v0 ((p + 1) * 2⁻¹)
  have B3 := abs_rpow_ne b0 (p + 1)
  have C3 := abs_rpow_ne c0 (p + 1)
  have S3 := abs_rpow_ne s0 (p + 1)
  have S4 := abs_rpow_ne (mul_ne_zero b0 s0) (p + 1)
  have V := hF.2
  have V' := V.imp_right And.right
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [b0, s0, V, V', u0, v0, U3, V3, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · simp only [b0, s0, c0, h1, h1', u0, v0, f0, g0, S4, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · rw [e1, mul_assoc (K * _), key, abs_one, Real.one_rpow, abs_mul_rpow, abs_mul_rpow, abs_mul_rpow, abs_inv_rpow]
    field_simp
  · rw [Real.rpow_add_one T0]
    generalize (g * (S * C⁻¹)) ^ p = X
    generalize (a + b * S) ^ m = Y
    generalize |a + b * S| ^ ((p + 1) * 2⁻¹) = U at *
    generalize |a + -1 * (b * S)| ^ ((p + 1) * 2⁻¹) = W at *
    generalize |b * S| ^ (p + 1) = Z at *
    field_simp
  · simp only [b0, c0, f0, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]

end OSR.Rubi.S4_1_1_3
