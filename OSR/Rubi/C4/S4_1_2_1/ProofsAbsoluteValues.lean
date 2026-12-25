module

public import OSR.Toolkit.AbsoluteRatios
public import OSR.Rubi.C4.S4_1_2_1.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.2.1: real forms with absolute values -/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule103_real_form_v2fractional_real : CRule.HoldsFX rule103_real_form.heads rule103_real_form .real := by
  refine ⟨by simp [Supported, rule103_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule103_real_form] at hc h0 ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .csc u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).fnDefined .cot u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (Interp.real.withExt E).sin (e + f * t) ≠ 0 := by tauto
  have eS := cS.eventually_ne s0'
  obtain ⟨K, hK⟩ := scaled_power_near (u := fun x => c + d * ((Interp.real.withExt E).sin (e + f * x))⁻¹) (w := fun x => (d + c * (Interp.real.withExt E).sin (e + f * x)) * ((Interp.real.withExt E).sin (e + f * x))⁻¹) (κ := 1) (p := n) (t := t)
    (((cS.const_mul c).const_add d).mul (cS.inv₀ s0')) (eS.mono fun x hx => by beta_reduce at hx ⊢; field_simp; ring) (by tauto)
  refine ⟨K, (eS.and (hK)).mono fun x ⟨z0, w1, e1⟩ hF => ?_⟩
  beta_reduce at z0 e1 w1
  have q1 := left_ne_zero_of_mul w1
  generalize (Interp.real.withExt E).sin (e + f * x) = Z at *
  have Z' := abs_rpow_ne z0; have Q1 := abs_rpow_ne q1
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [z0, q1, Q1, Z', not_false_eq_true, true_or, and_true]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [z0, mul_eq_zero, q1, Q1, Z', or_false, not_false_eq_true, true_or, and_true, true_and]
    try tauto
  · rw [e1]
    simp only [abs_mul_rpow, abs_inv_rpow, abs_rpow_add z0]
    have := abs_rpow_ne q1 n; have := abs_rpow_ne z0 n
    generalize |d + c * Z| ^ n = A1 at *
    field_simp
  · rw [e1]
    simp only [abs_mul_rpow, abs_inv_rpow, abs_rpow_add z0]
    have := abs_rpow_ne q1 n; have := abs_rpow_ne z0 n
    generalize |d + c * Z| ^ n = A1 at *
    field_simp

theorem rule104_real_form_v2fractional_real : CRule.HoldsFX rule104_real_form.heads rule104_real_form .real := by
  refine ⟨by simp [Supported, rule104_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule104_real_form] at hc h0 ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .csc u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).fnDefined .cot u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (Interp.real.withExt E).cos (e + f * t) ≠ 0 := by tauto
  have eC := cC.eventually_ne c0'
  obtain ⟨K, hK⟩ := scaled_power_near (u := fun x => c + d * ((Interp.real.withExt E).cos (e + f * x))⁻¹) (w := fun x => (d + c * (Interp.real.withExt E).cos (e + f * x)) * ((Interp.real.withExt E).cos (e + f * x))⁻¹) (κ := 1) (p := n) (t := t)
    (((cC.const_mul c).const_add d).mul (cC.inv₀ c0')) (eC.mono fun x hx => by beta_reduce at hx ⊢; field_simp; ring) (by tauto)
  refine ⟨K, (eC.and (hK)).mono fun x ⟨z0, w1, e1⟩ hF => ?_⟩
  beta_reduce at z0 e1 w1
  have q1 := left_ne_zero_of_mul w1
  generalize (Interp.real.withExt E).cos (e + f * x) = Z at *
  have Z' := abs_rpow_ne z0; have Q1 := abs_rpow_ne q1
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [z0, q1, Q1, Z', not_false_eq_true, true_or, and_true]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [z0, mul_eq_zero, q1, Q1, Z', or_false, not_false_eq_true, true_or, and_true, true_and]
    try tauto
  · rw [e1]
    simp only [abs_mul_rpow, abs_inv_rpow, abs_rpow_add z0]
    have := abs_rpow_ne q1 n; have := abs_rpow_ne z0 n
    generalize |d + c * Z| ^ n = A1 at *
    field_simp
  · rw [e1]
    simp only [abs_mul_rpow, abs_inv_rpow, abs_rpow_add z0]
    have := abs_rpow_ne q1 n; have := abs_rpow_ne z0 n
    generalize |d + c * Z| ^ n = A1 at *
    field_simp

end OSR.Rubi.S4_1_2_1
