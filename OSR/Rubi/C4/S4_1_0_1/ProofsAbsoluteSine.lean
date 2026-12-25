module

public import OSR.Rubi.C4.S4_1_0_1.StatedAbsoluteSine
public import OSR.Toolkit.AbsoluteFactors
public import OSR.Toolkit.AbsoluteRatios
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RealRootSigns
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.0.1: the square root of the absolute value of sin(2 e + 2 f x) -/

namespace OSR.Rubi.S4_1_0_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule12_real_form_v2fractional_real : CRule.HoldsFX rule12_real_form.heads rule12_real_form .real := by
  refine ⟨by simp [Supported, rule12_real_form.heads], fun E _ => ?_⟩
  have L := Laws.realWith E
  refine L.reduction_value (by decide) fun env hc t h0 => ?_
  simp only [Doms, and_true]
  slope_values [rule12_real_form] at hc h0 ⊢
  simp only [withExt_abs, withExt_abs_defined, true_and, and_true, realWith_pow_eq, realWith_powDefined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  simp only [rootDefined_withExt, sqrt_withExt, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (Interp.real.withExt E).fnDefined .csc u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).fnDefined .sec u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (Interp.real.withExt E).fnDefined .cot u ↔ (Interp.real.withExt E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (Interp.real.withExt E).tanDefined u ↔ (Interp.real.withExt E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (Interp.real.withExt E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (Interp.real.withExt E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have pS : 0 < a * (Interp.real.withExt E).sin (e + f * t) := arg_pos_of_sqrt_ne (left_ne_zero_of_mul h0.2)
  have pC : 0 < b * (Interp.real.withExt E).cos (e + f * t) := arg_pos_of_sqrt_ne (right_ne_zero_of_mul h0.2)
  obtain ⟨K, k0, hK⟩ := scaled_sqrt_near (u := fun x => a * (Interp.real.withExt E).sin (e + f * x)) (w := fun x => (Interp.real.withExt E).sin (e + f * x)) (κ := a) (t := t) cS
    (.of_forall fun x => rfl) pS
  obtain ⟨M, m0, hM⟩ := scaled_sqrt_near (u := fun x => b * (Interp.real.withExt E).cos (e + f * x)) (w := fun x => (Interp.real.withExt E).cos (e + f * x)) (κ := b) (t := t) cC
    (.of_forall fun x => rfl) pC
  refine ⟨√|2| * (K * M)⁻¹, (hK.and hM).mono fun x ⟨⟨s0, e1⟩, c0, e2⟩ hF => ?_⟩
  beta_reduce at s0 c0 e1 e2
  have hs : (Interp.real.withExt E).sin (2 * e + 2 * f * x) = 2 * (Interp.real.withExt E).sin (e + f * x) * (Interp.real.withExt E).cos (e + f * x) := by
    rw [← L.fn.sin_two]
    congr 1
    ring
  rw [hs, abs_mul, abs_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _)]
  generalize (Interp.real.withExt E).sin (e + f * x) = S at *
  generalize (Interp.real.withExt E).cos (e + f * x) = C at *
  rw [e1, e2] at hF ⊢
  have S' := sqrt_abs_ne s0
  have C' := sqrt_abs_ne c0
  have T' : √|(2 : ℝ)| ≠ 0 := sqrt_abs_ne two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · try simp only [hF, true_and, and_true]
    try simp only [S', C', T', k0, m0, mul_eq_zero, or_false, not_false_eq_true, true_and, and_true]
    try tauto
  · try simp only [hF, true_and, and_true]
    try simp only [S', C', T', k0, m0, mul_eq_zero, or_false, not_false_eq_true, true_and, and_true]
    try tauto
  · field_simp
    exact ⟨trivial, trivial⟩

end OSR.Rubi.S4_1_0_1
