module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Rubi section 4.1.2.3: real forms with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm.heads rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_02_03Rule031SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨j, rfl⟩ := hc
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) ≠ 0 := by tauto
  have eS := cS.eventually_ne s0'
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => g * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) (κ := g) (p := p) (t := t)
    (cS) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K, (eS.and hK).mono fun x ⟨z0, _, e1⟩ hF => ?_⟩
  beta_reduce at z0 e1
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = Z at *
  have fr : a + b * Z = (b + a * Z⁻¹) * Z := by field_simp; try ring
  have f0 : a + b * Z ≠ 0 := by
    first | exact base_ne_zero_of_rpow_defined hF.1.2 | exact base_ne_zero_of_rpow_defined hF.2.2 | exact base_ne_zero_of_rpow_defined hF.1.2.2 | exact base_ne_zero_of_rpow_defined hF.2.2.2 | exact base_ne_zero_of_rpow_defined hF.2 | tauto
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

theorem rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm.heads rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_02_03Rule037CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨j, rfl⟩ := hc
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) ≠ 0 := by tauto
  have eS := cS.eventually_ne s0'
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => g * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (w := fun x => ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (κ := g) (p := p) (t := t)
    (cS.inv₀ s0') (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K, (eS.and hK).mono fun x ⟨z0, _, e1⟩ hF => ?_⟩
  beta_reduce at z0 e1
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = Z at *
  have fr : c + d * Z⁻¹ = (d + c * Z) * Z⁻¹ := by field_simp; try ring
  have f0 : c + d * Z⁻¹ ≠ 0 := by
    first | exact base_ne_zero_of_rpow_defined hF.1.2 | exact base_ne_zero_of_rpow_defined hF.2.2 | exact base_ne_zero_of_rpow_defined hF.1.2.2 | exact base_ne_zero_of_rpow_defined hF.2.2.2 | exact base_ne_zero_of_rpow_defined hF.2 | tauto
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

theorem rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm.heads rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_02_03Rule038CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) ≠ 0 := by tauto
  have eS := cS.eventually_ne s0'
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) (w := fun x => a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) (κ := 1) (p := m) (t := t)
    ((cS.const_mul b).const_add a) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K * |g| ^ m, (eS.and hK).mono fun x ⟨z0, w1, e1⟩ hF => ?_⟩
  beta_reduce at z0 w1 e1
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = Z at *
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

end OSR.Rubi
