module

public import OSR.Toolkit.AbsoluteRatios
public import OSR.Rubi.C4.S4_1_1_3.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.1.3: real forms with absolute values -/

namespace OSR.Rubi.S4_1_1_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule25_real_form_v2fractional_real : CRule.HoldsFX rule25_real_form.heads rule25_real_form .real := by
  refine ⟨by simp [Supported, rule25_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value_near (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule25_real_form] at hc h0 ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .csc u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).fnDefined .cot u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  obtain ⟨b0, f0⟩ := hc
  have c0' : (Interp.real.withExt E).cos (e + f * t) ≠ 0 := by have := h0.self_of_nhds; tauto
  have eC := cC.eventually_ne c0'
  have hp := scaled_tan_pos (e := e) (t := t) b0 f0 (h0.mono fun x hx => ⟨by tauto, by tauto⟩)
  obtain ⟨M, m0, hM⟩ := scaled_sqrt_near (u := fun x => g * ((Interp.real.withExt E).sin (e + f * x) * ((Interp.real.withExt E).cos (e + f * x))⁻¹))
    (w := fun x => (Interp.real.withExt E).sin (e + f * x) * ((Interp.real.withExt E).cos (e + f * x))⁻¹) (κ := g) (t := t) (cS.mul (cC.inv₀ c0')) (.of_forall fun x => rfl) hp
  refine ⟨M, (eC.and (hM)).mono fun x ⟨c0, w0, e1⟩ hF => ?_⟩
  beta_reduce at c0 w0 e1
  have s0 := left_ne_zero_of_mul w0
  generalize (Interp.real.withExt E).sin (e + f * x) = S at *
  generalize (Interp.real.withExt E).cos (e + f * x) = C at *
  rw [sqrt_abs_mul_inv] at e1
  have S' := sqrt_abs_ne s0
  have C' := sqrt_abs_ne c0
  have aa : a + b * S ≠ 0 := by
    intro h
    simp [h] at hF
  first | rw [e1] at hF ⊢ | rw [e1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [s0, c0, S', C', m0, mul_eq_zero, inv_eq_zero, aa, or_false, false_or, not_false_eq_true, and_true, true_and]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [s0, c0, S', C', m0, mul_eq_zero, inv_eq_zero, aa, or_false, false_or, not_false_eq_true, and_true, true_and]
    try tauto
  · field_simp
  · field_simp

theorem rule26_real_form_v2fractional_real : CRule.HoldsFX rule26_real_form.heads rule26_real_form .real := by
  refine ⟨by simp [Supported, rule26_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule26_real_form] at hc h0 ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .csc u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).fnDefined .cot u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (Interp.real.withExt E).cos (e + f * t) ≠ 0 := by tauto
  have eC := cC.eventually_ne c0'
  have hp := arg_pos_of_sqrt_ne (v := g * ((Interp.real.withExt E).sin (e + f * t) * ((Interp.real.withExt E).cos (e + f * t))⁻¹)) (by first | tauto | (intro h; rw [h] at h0; simp at h0))
  obtain ⟨M, m0, hM⟩ := scaled_sqrt_near (u := fun x => g * ((Interp.real.withExt E).sin (e + f * x) * ((Interp.real.withExt E).cos (e + f * x))⁻¹))
    (w := fun x => (Interp.real.withExt E).sin (e + f * x) * ((Interp.real.withExt E).cos (e + f * x))⁻¹) (κ := g) (t := t) (cS.mul (cC.inv₀ c0')) (.of_forall fun x => rfl) hp
  refine ⟨M⁻¹, (eC.and (hM)).mono fun x ⟨c0, w0, e1⟩ hF => ?_⟩
  beta_reduce at c0 w0 e1
  have s0 := left_ne_zero_of_mul w0
  generalize (Interp.real.withExt E).sin (e + f * x) = S at *
  generalize (Interp.real.withExt E).cos (e + f * x) = C at *
  rw [sqrt_abs_mul_inv] at e1
  have S' := sqrt_abs_ne s0
  have C' := sqrt_abs_ne c0
  have aa : a + b * S ≠ 0 := by
    intro h
    simp [h] at hF
  first | rw [e1] at hF ⊢ | rw [e1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [s0, c0, S', C', m0, mul_eq_zero, inv_eq_zero, aa, or_false, false_or, not_false_eq_true, and_true, true_and]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [s0, c0, S', C', m0, mul_eq_zero, inv_eq_zero, aa, or_false, false_or, not_false_eq_true, and_true, true_and]
    try tauto
  · field_simp
  · field_simp

end OSR.Rubi.S4_1_1_3
