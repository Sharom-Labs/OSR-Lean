module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedAbsoluteFactors
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.5.2.1: substitutions with absolute values in the factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_02_01Rule010TwoPowersOfLinearInCscSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule010TwoPowersOfLinearInCscSubstitutionRealForm.heads rubi04_05_02_01Rule010TwoPowersOfLinearInCscSubstitutionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule010TwoPowersOfLinearInCscSubstitutionRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz ⊢
  slope_values [rubi04_05_02_01Rule010TwoPowersOfLinearInCscSubstitutionRealForm] at hc h0 hz ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.cot_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 hz ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) ≠ 0 := by tauto
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by
    intro h
    have q := L.fn.sq (e + f * t)
    have h1 : a + b * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t))⁻¹ ≠ 0 := base_ne_zero_of_rpow_defined (p := m) (by tauto)
    have h2 : c + d * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t))⁻¹ ≠ 0 := base_ne_zero_of_rpow_defined (p := n) (by tauto)
    generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) = S at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) = C at *
    refine mul_ne_zero h1 h2 ?_
    field_simp
    grind
  obtain ⟨θ, θ2, hθ⟩ := exists_sign_eventually_abs_eq_mul (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (cC.mul (cS.inv₀ s0')) (mul_ne_zero c0' (inv_ne_zero s0'))
  refine ⟨-1 * |a * c| * (f * √|a * c| * θ)⁻¹, ((cS.eventually_ne s0').and ((cC.eventually_ne c0').and hθ)).mono fun x ⟨s0, c0, _, e2⟩ hF => ?_⟩
  have q := L.fn.sq (e + f * x)
  have g1 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  beta_reduce at s0 c0 e2
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
  have a0 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -hc.2.1)
    subst b0
    simp at hF
  have b0 : b ≠ 0 := by
    rintro rfl
    exact a0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hc.2.1))
  have bd : b * d = -(a * c) := mul_left_cancel₀ b0 (by linear_combination a * hc.1 - d * hc.2.1)
  have hXY : √|a + b * S⁻¹| * √|c + d * S⁻¹| = √|a * c| * (θ * (C * S⁻¹)) := by
    rw [← e2]
    exact sqrt_abs_mul_sqrt_abs (by field_simp; grind)
  have hT : θ ≠ 0 := by rintro rfl; norm_num at θ2
  have f0 : f ≠ 0 := by first | exact hc.2 | exact hc.2.2 | exact hc.2.2.2 | exact hc.2.2.2.2 | tauto
  have w0 := mul_ne_zero c0 (inv_ne_zero s0)
  have c1 : c ≠ 0 := by
    rintro rfl
    have d1 : d = 0 := by simpa [b0] using bd
    subst d1
    simp at hF
  have kk0 : a * c ≠ 0 := mul_ne_zero a0 c1
  have hR : √|a * c| * √|a * c| = |a * c| := Real.mul_self_sqrt (abs_nonneg _)
  have R0 := sqrt_abs_ne kk0
  have XY0 := hXY ▸ mul_ne_zero R0 (mul_ne_zero hT w0)
  have X0 := left_ne_zero_of_mul XY0
  have Y0 := right_ne_zero_of_mul XY0
  have W0 := hF.1.2
  have W1 := hF.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s0, g1, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · simp only [s0, f0, c0, g1, X0, Y0, W0, W1, abs_nonneg, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · simp only [s0, f0, c0, g1, X0, Y0, W0, W1, abs_nonneg, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · rw [mul_assoc f, hXY]
    field_simp
  · skip
    generalize (a + b * S⁻¹) ^ m = P0
    generalize (c + d * S⁻¹) ^ n = P1
    generalize √|a + b * S⁻¹| = X at *
    generalize √|c + d * S⁻¹| = Y at *
    generalize √|a * c| = R at *
    obtain rfl : Y = R * (θ * (C * S⁻¹)) / X := by
      rw [← hXY]
      field_simp
    rw [← hR]
    rcases mul_self_eq_one_iff.1 θ2 with rfl | rfl
    · field_simp
      try first | ring1 | grind
    · field_simp
      try first | ring1 | grind
  · simp only [s0, c0, f0, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]

end OSR.Rubi
