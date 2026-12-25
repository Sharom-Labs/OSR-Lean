module

public import OSR.Toolkit.AbsoluteRatios
public import OSR.Rubi.C4.S4_1_2_3.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.2.3: real forms with absolute values -/

namespace OSR.Rubi.S4_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule31_real_form_v2fractional_real : CRule.HoldsFX rule31_real_form.heads rule31_real_form .real := by
  refine ⟨by simp [Supported, rule31_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule31_real_form] at hc h0 ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨j, rfl⟩ := hc
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .csc u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).fnDefined .cot u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (Interp.real.withExt E).sin (e + f * t) ≠ 0 := by tauto
  have eS := cS.eventually_ne s0'
  obtain ⟨K, hK⟩ := scaled_power_near (u := fun x => g * (Interp.real.withExt E).sin (e + f * x)) (w := fun x => (Interp.real.withExt E).sin (e + f * x)) (κ := g) (p := p) (t := t)
    (cS) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K, (eS.and hK).mono fun x ⟨z0, _, e1⟩ hF => ?_⟩
  beta_reduce at z0 e1
  generalize (Interp.real.withExt E).sin (e + f * x) = Z at *
  have fr : a + b * Z = (b + a * Z⁻¹) * Z := by field_simp; try ring
  have f0 : a + b * Z ≠ 0 := by
    first | exact real_base_ne hF.1.2 | exact real_base_ne hF.2.2 | exact real_base_ne hF.1.2.2 | exact real_base_ne hF.2.2.2 | exact real_base_ne hF.2 | tauto
  have f1 := left_ne_zero_of_mul (fr ▸ f0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [Real.rpow_intCast, abs_mul_rpow, abs_inv_rpow, mul_eq_zero, inv_eq_zero, z0, f1, abs_rpow_ne z0 p, zpow_ne_zero j z0, zpow_ne_zero j (inv_ne_zero z0), or_false, not_false_eq_true, Int.cast_inj, exists_eq', true_and, and_true, or_true, true_or]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [mul_eq_zero, inv_eq_zero, z0, or_false, not_false_eq_true, true_and, true_or, and_true]
    try tauto
  · rw [e1]
    simp only [abs_mul_rpow, abs_inv_rpow]
    have := abs_rpow_ne z0 p; have := zpow_ne_zero j z0
    field_simp
  · rw [e1, fr]
    simp only [Real.rpow_intCast, abs_mul_rpow, abs_inv_rpow, mul_zpow, inv_zpow]
    have := abs_rpow_ne z0 p; have := zpow_ne_zero j z0
    field_simp

theorem rule37_real_form_v2fractional_real : CRule.HoldsFX rule37_real_form.heads rule37_real_form .real := by
  refine ⟨by simp [Supported, rule37_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule37_real_form] at hc h0 ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨j, rfl⟩ := hc
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .csc u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).fnDefined .cot u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (Interp.real.withExt E).sin (e + f * t) ≠ 0 := by tauto
  have eS := cS.eventually_ne s0'
  obtain ⟨K, hK⟩ := scaled_power_near (u := fun x => g * ((Interp.real.withExt E).sin (e + f * x))⁻¹) (w := fun x => ((Interp.real.withExt E).sin (e + f * x))⁻¹) (κ := g) (p := p) (t := t)
    (cS.inv₀ s0') (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K, (eS.and hK).mono fun x ⟨z0, _, e1⟩ hF => ?_⟩
  beta_reduce at z0 e1
  generalize (Interp.real.withExt E).sin (e + f * x) = Z at *
  have fr : c + d * Z⁻¹ = (d + c * Z) * Z⁻¹ := by field_simp; try ring
  have f0 : c + d * Z⁻¹ ≠ 0 := by
    first | exact real_base_ne hF.1.2 | exact real_base_ne hF.2.2 | exact real_base_ne hF.1.2.2 | exact real_base_ne hF.2.2.2 | exact real_base_ne hF.2 | tauto
  have f1 := left_ne_zero_of_mul (fr ▸ f0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [Real.rpow_intCast, abs_mul_rpow, abs_inv_rpow, mul_eq_zero, inv_eq_zero, z0, f1, abs_rpow_ne z0 p, zpow_ne_zero j z0, zpow_ne_zero j (inv_ne_zero z0), or_false, not_false_eq_true, Int.cast_inj, exists_eq', true_and, and_true, or_true, true_or]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [mul_eq_zero, inv_eq_zero, z0, or_false, not_false_eq_true, true_and, true_or, and_true]
    try tauto
  · rw [e1]
    simp only [abs_mul_rpow, abs_inv_rpow]
    have := abs_rpow_ne z0 p; have := zpow_ne_zero j z0
    field_simp
  · rw [e1, fr]
    simp only [Real.rpow_intCast, abs_mul_rpow, abs_inv_rpow, mul_zpow, inv_zpow]
    have := abs_rpow_ne z0 p; have := zpow_ne_zero j z0
    field_simp

theorem rule38_real_form_v2fractional_real : CRule.HoldsFX rule38_real_form.heads rule38_real_form .real := by
  refine ⟨by simp [Supported, rule38_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule38_real_form] at hc h0 ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .csc u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).fnDefined .cot u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (Interp.real.withExt E).sin (e + f * t) ≠ 0 := by tauto
  have eS := cS.eventually_ne s0'
  obtain ⟨K, hK⟩ := scaled_power_near (u := fun x => a + b * (Interp.real.withExt E).sin (e + f * x)) (w := fun x => a + b * (Interp.real.withExt E).sin (e + f * x)) (κ := 1) (p := m) (t := t)
    ((cS.const_mul b).const_add a) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K * |g| ^ m, (eS.and hK).mono fun x ⟨z0, w1, e1⟩ hF => ?_⟩
  beta_reduce at z0 w1 e1
  generalize (Interp.real.withExt E).sin (e + f * x) = Z at *
  have g0 : g ≠ 0 := by rintro rfl; simp at hF
  have fr : a + b * Z = (b + a * Z⁻¹) * Z := by field_simp; ring
  have f1 := left_ne_zero_of_mul (fr ▸ w1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [mul_eq_zero, inv_eq_zero, z0, g0, f1, abs_rpow_ne (mul_ne_zero g0 (inv_ne_zero z0)) m, or_false, not_false_eq_true, true_and, and_true, true_or]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [mul_eq_zero, inv_eq_zero, z0, g0, f1, abs_rpow_ne f1 m, or_false, not_false_eq_true, true_and, and_true, true_or]
    try tauto
  · rw [e1, fr]
    simp only [abs_mul_rpow, abs_inv_rpow]
    have := abs_rpow_ne f1 m; have := abs_rpow_ne z0 m
    generalize |b + a * Z⁻¹| ^ m = A at *
    field_simp
  · rw [e1, fr]
    simp only [abs_mul_rpow, abs_inv_rpow]
    have := abs_rpow_ne f1 m; have := abs_rpow_ne z0 m; have := abs_rpow_ne g0 m
    generalize |b + a * Z⁻¹| ^ m = A at *
    field_simp

end OSR.Rubi.S4_1_2_3
