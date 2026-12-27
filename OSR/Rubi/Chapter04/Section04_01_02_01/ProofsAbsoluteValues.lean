module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Rubi section 4.1.2.1: real forms with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm.heads rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_02_01Rule103PowerOfLinearInSinTimesPowerOfLinearInCscRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) ≠ 0 := by tauto
  have eS := cS.eventually_ne s0'
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => c + d * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (w := fun x => (d + c * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (κ := 1) (p := n) (t := t)
    (((cS.const_mul c).const_add d).mul (cS.inv₀ s0')) (eS.mono fun x hx => by beta_reduce at hx ⊢; field_simp; ring) (by tauto)
  refine ⟨K, (eS.and (hK)).mono fun x ⟨z0, w1, e1⟩ hF => ?_⟩
  beta_reduce at z0 e1 w1
  have q1 := left_ne_zero_of_mul w1
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = Z at *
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

theorem rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewritingRealForm.heads rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_02_01Rule104PowerOfLinearInCosTimesPowerOfLinearInSecRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by tauto
  have eC := cC.eventually_ne c0'
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => c + d * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (w := fun x => (d + c * (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) * ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹) (κ := 1) (p := n) (t := t)
    (((cC.const_mul c).const_add d).mul (cC.inv₀ c0')) (eC.mono fun x hx => by beta_reduce at hx ⊢; field_simp; ring) (by tauto)
  refine ⟨K, (eC.and (hK)).mono fun x ⟨z0, w1, e1⟩ hF => ?_⟩
  beta_reduce at z0 e1 w1
  have q1 := left_ne_zero_of_mul w1
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = Z at *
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

end OSR.Rubi
