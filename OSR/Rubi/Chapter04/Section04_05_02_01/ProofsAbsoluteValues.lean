module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedAbsoluteValues
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Rubi section 4.5.2.1: real forms with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingRealForm.heads rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_02_01Rule042TwoPowersOfLinearInCscRewritingRealForm] at hc h0 ⊢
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
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => a + b * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (w := fun x => (b + a * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (κ := 1) (p := m) (t := t)
    (((cS.const_mul a).const_add b).mul (cS.inv₀ s0')) (eS.mono fun x hx => by beta_reduce at hx ⊢; field_simp; ring) (by tauto)
  obtain ⟨M, hM⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => c + d * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (w := fun x => (d + c * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (κ := 1) (p := n) (t := t)
    (((cS.const_mul c).const_add d).mul (cS.inv₀ s0')) (eS.mono fun x hx => by beta_reduce at hx ⊢; field_simp; ring) (by tauto)
  refine ⟨K * M, (eS.and (hK.and hM)).mono fun x ⟨z0, ⟨w1, e1⟩, w2, e2⟩ hF => ?_⟩
  beta_reduce at z0 e1 w1 e2 w2
  have q1 := left_ne_zero_of_mul w1
  have q2 := left_ne_zero_of_mul w2
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = Z at *
  have Z' := abs_rpow_ne z0; have Q1 := abs_rpow_ne q1; have Q2 := abs_rpow_ne q2
  refine ⟨?_, ?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [z0, q1, Q1, q2, Q2, Z', not_false_eq_true, true_or, and_true]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [z0, mul_eq_zero, q1, Q1, q2, Q2, Z', or_false, not_false_eq_true, true_or, and_true, true_and]
    try tauto
  · rw [e1, e2]
    simp only [abs_mul_rpow, abs_inv_rpow, abs_rpow_add z0]
    have := abs_rpow_ne q1 m; have := abs_rpow_ne z0 m
    have := abs_rpow_ne q2 n; have := abs_rpow_ne z0 n
    generalize |b + a * Z| ^ m = A1 at *
    generalize |d + c * Z| ^ n = A2 at *
    field_simp
  · rw [e1, e2]
    simp only [abs_mul_rpow, abs_inv_rpow, abs_rpow_add z0]
    have := abs_rpow_ne q1 m; have := abs_rpow_ne z0 m
    have := abs_rpow_ne q2 n; have := abs_rpow_ne z0 n
    generalize |b + a * Z| ^ m = A1 at *
    generalize |d + c * Z| ^ n = A2 at *
    field_simp

end OSR.Rubi
