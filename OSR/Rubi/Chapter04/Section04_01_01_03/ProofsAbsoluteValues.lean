module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Rubi section 4.1.1.3: real forms with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewritingRealForm.heads rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values_near (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_01_03Rule025SqrtTanOverLinearInSinRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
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
  obtain ⟨M, m0, hM⟩ := exists_eventually_sqrt_eq_mul_sqrt_abs (u := fun x => g * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹))
    (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (κ := g) (t := t) (cS.mul (cC.inv₀ c0')) (.of_forall fun x => rfl) hp
  refine ⟨M, (eC.and (hM)).mono fun x ⟨c0, w0, e1⟩ hF => ?_⟩
  beta_reduce at c0 w0 e1
  have s0 := left_ne_zero_of_mul w0
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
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

theorem rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewritingRealForm.heads rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_01_03Rule026OneOverProductOfSqrtTanAndLinearInSinRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by tauto
  have eC := cC.eventually_ne c0'
  have hp := pos_of_real_sqrt_ne_zero (v := g * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t))⁻¹)) (by first | tauto | (intro h; rw [h] at h0; simp at h0))
  obtain ⟨M, m0, hM⟩ := exists_eventually_sqrt_eq_mul_sqrt_abs (u := fun x => g * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹))
    (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (κ := g) (t := t) (cS.mul (cC.inv₀ c0')) (.of_forall fun x => rfl) hp
  refine ⟨M⁻¹, (eC.and (hM)).mono fun x ⟨c0, w0, e1⟩ hF => ?_⟩
  beta_reduce at c0 w0 e1
  have s0 := left_ne_zero_of_mul w0
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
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

end OSR.Rubi
