module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedAbsoluteSine
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRootSigns

@[expose] public section

/-! # Rubi section 4.1.0.1: the square root of the absolute value of sin(2 e + 2 f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm.heads rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl, show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have pS : 0 < a * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) := pos_of_real_sqrt_ne_zero (left_ne_zero_of_mul h0.2)
  have pC : 0 < b * (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) := pos_of_real_sqrt_ne_zero (right_ne_zero_of_mul h0.2)
  obtain ⟨K, k0, hK⟩ := exists_eventually_sqrt_eq_mul_sqrt_abs (u := fun x => a * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) (κ := a) (t := t) cS
    (.of_forall fun x => rfl) pS
  obtain ⟨M, m0, hM⟩ := exists_eventually_sqrt_eq_mul_sqrt_abs (u := fun x => b * (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) (κ := b) (t := t) cC
    (.of_forall fun x => rfl) pC
  refine ⟨√|2| * (K * M)⁻¹, (hK.and hM).mono fun x ⟨⟨s0, e1⟩, c0, e2⟩ hF => ?_⟩
  beta_reduce at s0 c0 e1 e2
  have hs : (FieldInterpretation.real.withHeadInterpretation E).sin (2 * e + 2 * f * x) = 2 * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) := by
    rw [← L.fn.sin_two]
    congr 1
    ring
  rw [hs, abs_mul, abs_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (abs_nonneg _)]
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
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

end OSR.Rubi
