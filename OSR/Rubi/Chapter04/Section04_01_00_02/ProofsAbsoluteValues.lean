module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Rubi section 4.1.0.2: real forms with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_00_02Rule026SecOverSqrtTanRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule026SecOverSqrtTanRewritingRealForm.heads rubi04_01_00_02Rule026SecOverSqrtTanRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule026SecOverSqrtTanRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_00_02Rule026SecOverSqrtTanRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "b" = b, env "e" = e, env "f" = f at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by tauto
  have eC := cC.eventually_ne c0'
  have hp := pos_of_real_sqrt_ne_zero (v := b * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t))⁻¹)) (by first | tauto | (intro h; rw [h] at h0; simp at h0))
  obtain ⟨M, m0, hM⟩ := exists_eventually_sqrt_eq_mul_sqrt_abs (u := fun x => b * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹))
    (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (κ := b) (t := t) (cS.mul (cC.inv₀ c0')) (.of_forall fun x => rfl) hp
  obtain ⟨θ, θ2, hθ⟩ := exists_sign_eventually_abs_eq_mul cC c0'
  refine ⟨θ * M⁻¹, (eC.and (hθ.and hM)).mono fun x ⟨c0, ⟨_, e2⟩, w0, e1⟩ hF => ?_⟩
  beta_reduce at c0 w0 e1 e2
  have s0 := left_ne_zero_of_mul w0
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
  rw [sqrt_abs_mul_inv] at e1
  have S' := sqrt_abs_ne s0
  have C' := sqrt_abs_ne c0
  have q := Real.mul_self_sqrt (abs_nonneg C)
  rw [e2] at q C' e1 ⊢
  have hθ0 : θ ≠ 0 := by rintro rfl; norm_num at θ2
  first | rw [e1] at hF ⊢ | rw [e1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [s0, c0, S', C', m0, mul_eq_zero, inv_eq_zero, or_false, false_or, not_false_eq_true, and_true, true_and]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [s0, c0, S', C', m0, mul_eq_zero, inv_eq_zero, or_false, false_or, not_false_eq_true, and_true, true_and]
    try tauto
  · generalize √|S| = X at *
    generalize √(θ * C) = Y at *
    field_simp
    grind
  · generalize √|S| = X at *
    generalize √(θ * C) = Y at *
    field_simp
    grind

theorem rubi04_01_00_02Rule027SqrtTanOverSecRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule027SqrtTanOverSecRewritingRealForm.heads rubi04_01_00_02Rule027SqrtTanOverSecRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule027SqrtTanOverSecRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values_near (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_00_02Rule027SqrtTanOverSecRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "b" = b, env "e" = e, env "f" = f at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  obtain ⟨b0, f0⟩ := hc
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by have := h0.self_of_nhds; tauto
  have eC := cC.eventually_ne c0'
  have hp := mul_tan_linear_pos_of_eventually_nonneg (e := e) (t := t) b0 f0 (h0.mono fun x hx => ⟨by tauto, by tauto⟩)
  obtain ⟨M, m0, hM⟩ := exists_eventually_sqrt_eq_mul_sqrt_abs (u := fun x => b * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹))
    (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (κ := b) (t := t) (cS.mul (cC.inv₀ c0')) (.of_forall fun x => rfl) hp
  obtain ⟨θ, θ2, hθ⟩ := exists_sign_eventually_abs_eq_mul cC c0'
  refine ⟨M * θ, (eC.and (hθ.and hM)).mono fun x ⟨c0, ⟨_, e2⟩, w0, e1⟩ hF => ?_⟩
  beta_reduce at c0 w0 e1 e2
  have s0 := left_ne_zero_of_mul w0
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
  rw [sqrt_abs_mul_inv] at e1
  have S' := sqrt_abs_ne s0
  have C' := sqrt_abs_ne c0
  have q := Real.mul_self_sqrt (abs_nonneg C)
  rw [e2] at q C' e1 ⊢
  have hθ0 : θ ≠ 0 := by rintro rfl; norm_num at θ2
  first | rw [e1] at hF ⊢ | rw [e1]
  refine ⟨?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [s0, c0, S', C', m0, mul_eq_zero, inv_eq_zero, or_false, false_or, not_false_eq_true, and_true, true_and]
    try tauto
  · generalize √|S| = X at *
    generalize √(θ * C) = Y at *
    field_simp
    grind
  · generalize √|S| = X at *
    generalize √(θ * C) = Y at *
    field_simp
    grind

theorem rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingRealForm.heads rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by tauto
  have eC := cC.eventually_ne c0'
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => a * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (w := fun x => ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (κ := a) (p := m) (t := t)
    (cC.inv₀ c0') (.of_forall fun x => by beta_reduce; ring) (by tauto)
  obtain ⟨M, hM⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => b * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹)) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (κ := b) (p := n) (t := t)
    (cS.mul (cC.inv₀ c0')) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K * M * (|b| ^ n)⁻¹, (eC.and (hK.and hM)).mono fun x ⟨c0, ⟨_, e1⟩, w0, e2⟩ hF => ?_⟩
  beta_reduce at c0 e1 e2 w0
  have s0 : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ≠ 0 := left_ne_zero_of_mul w0
  have a0 : a ≠ 0 := by rintro rfl; simp at hF
  have b0 : b ≠ 0 := by rintro rfl; simp at hF
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
  have A := abs_rpow_ne a0; have B := abs_rpow_ne b0; have S' := abs_rpow_ne s0; have C' := abs_rpow_ne c0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [abs_ne_zero, mul_eq_zero, b0, s0, c0, C', not_false_eq_true, true_or, or_false, and_true, not_or, and_self]
  · simp only [abs_mul_rpow, abs_inv_rpow, mul_eq_zero, inv_eq_zero, a0, b0, s0, c0, A, B, C', S', or_false, not_false_eq_true, true_or, and_true]
    tauto
  · rw [e1, e2]
    simp only [abs_mul_rpow, abs_inv_rpow, abs_rpow_add a0, abs_rpow_add c0]
    have := A m; have := A n; have := B n; have := S' n; have := C' m; have := C' n
    field_simp
  · rw [e1, e2]
    simp only [abs_mul_rpow, abs_inv_rpow, abs_rpow_add c0]
    have := B n; have := S' n; have := C' m; have := C' n
    field_simp

end OSR.Rubi
