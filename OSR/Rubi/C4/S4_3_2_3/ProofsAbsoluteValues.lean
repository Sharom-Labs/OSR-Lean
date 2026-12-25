module

public import OSR.Toolkit.AbsoluteRatios
public import OSR.Rubi.C4.S4_3_2_3.StatedAbsoluteValues
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.3.2.3: real forms with absolute values -/

namespace OSR.Rubi.S4_3_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule7_real_form_v2fractional_real : CRule.HoldsFX rule7_real_form.heads rule7_real_form .real := by
  refine ⟨by simp [Supported, rule7_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule7_real_form] at hc h0 ⊢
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
  have c0' : (Interp.real.withExt E).cos (e + f * t) ≠ 0 := by tauto
  have eC := cC.eventually_ne c0'
  obtain ⟨K, hK⟩ := scaled_power_near (u := fun x => g * ((Interp.real.withExt E).sin (e + f * x) * ((Interp.real.withExt E).cos (e + f * x))⁻¹)) (w := fun x => (Interp.real.withExt E).sin (e + f * x) * ((Interp.real.withExt E).cos (e + f * x))⁻¹) (κ := g) (p := p) (t := t)
    (cS.mul (cC.inv₀ c0')) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K, ((eS.and eC).and hK).mono fun x ⟨⟨s0, c0⟩, _, e1⟩ hF => ?_⟩
  beta_reduce at s0 c0 e1
  generalize (Interp.real.withExt E).sin (e + f * x) = S at *
  generalize (Interp.real.withExt E).cos (e + f * x) = C at *
  have fr : a + b * (S * C⁻¹) = (b + a * (C * S⁻¹)) * (S * C⁻¹) := by field_simp; try ring
  have f0 : a + b * (S * C⁻¹) ≠ 0 := by
    first | exact real_base_ne hF.1.2 | exact real_base_ne hF.2.2 | exact real_base_ne hF.1.2.2 | exact real_base_ne hF.2.2.2 | exact real_base_ne hF.2 | tauto
  have f1 := left_ne_zero_of_mul (fr ▸ f0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [Real.rpow_intCast, abs_mul_rpow, abs_inv_rpow, mul_eq_zero, inv_eq_zero, s0, c0, f1, abs_rpow_ne s0 p, abs_rpow_ne c0 p, zpow_ne_zero j (mul_ne_zero c0 (inv_ne_zero s0)), or_false, not_false_eq_true, Int.cast_inj, exists_eq', true_and, and_true, or_true, true_or]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [mul_eq_zero, inv_eq_zero, s0, c0, or_false, not_false_eq_true, true_and, true_or, and_true]
    try tauto
  · rw [e1]
    simp only [abs_mul_rpow, abs_inv_rpow]
    have := abs_rpow_ne s0 p; have := abs_rpow_ne c0 p; have := zpow_ne_zero j s0; have := zpow_ne_zero j c0
    field_simp
  · rw [e1, fr]
    simp only [Real.rpow_intCast, abs_mul_rpow, abs_inv_rpow, mul_zpow, inv_zpow]
    have := abs_rpow_ne s0 p; have := abs_rpow_ne c0 p; have := zpow_ne_zero j s0; have := zpow_ne_zero j c0
    field_simp

end OSR.Rubi.S4_3_2_3
