module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedAbsoluteFactors
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.1.2: substitutions with absolute values in the factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionRealForm.heads rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz ⊢
  slope_values [rubi04_01_01_02Rule038CosPowerTimesPowerOfLinearInSinSubstitutionRealForm] at hc h0 hz ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.cot_eq, L.fn.csc_eq, L.fn.tan_eq, L.fn.sec_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .sec u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).tanDefined u ↔ (FieldInterpretation.real.withHeadInterpretation E).cos u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => g * (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) (κ := g) (p := p + -1) (t := t)
    cC (.of_forall fun x => rfl) (by have := real_power_condition_add_int (u := g * (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t)) (p := p) (-1) (by tauto); simpa using this)
  refine ⟨g * K * (f * |-(b ^ 2 * (a ^ 2 - b ^ 2)⁻¹)| ^ ((p + -1) * 2⁻¹))⁻¹, hK.mono fun x ⟨c0, e1⟩ hF => ?_⟩
  have q := L.fn.sq (e + f * x)
  beta_reduce at c0 e1
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
  obtain ⟨h2, b0, f0⟩ := hc
  have g0 : g ≠ 0 := left_ne_zero_of_mul (base_ne_zero_of_rpow_defined hF.1)
  have T0 := base_ne_zero_of_rpow_defined hF.1
  have m0 : a + -1 * b ≠ 0 := fun h => h2 (by linear_combination (a + b) * h)
  have m1 : a - b ≠ 0 := fun h => m0 (by linear_combination h)
  have p0 : a + b ≠ 0 := fun h => h2 (by linear_combination (a - b) * h)
  have k0 : a ^ 2 - b ^ 2 ≠ 0 := fun h => h2 (by linear_combination h)
  have h1 := real_power_condition_add_int (-1) hF.1
  rw [Int.cast_neg, Int.cast_one, show p + -1 = p + -1 from rfl] at h1
  have h1' := h1.imp_right And.right
  have hU : 1 + -1 * ((a + b * S) * (a + -1 * b)⁻¹) = -1 * b * (a + -1 * b)⁻¹ + -1 * b * S * (a + -1 * b)⁻¹ := by rw [show a + -1 * b = a - b by ring]; field_simp; ring
  have hW : 1 + -1 * ((a + b * S) * (a + b)⁻¹) = b * (a + b)⁻¹ + -1 * b * S * (a + b)⁻¹ := by field_simp; ring
  rw [hU, hW]
  have pr : (-1 * b * (a + -1 * b)⁻¹ + -1 * b * S * (a + -1 * b)⁻¹) * (b * (a + b)⁻¹ + -1 * b * S * (a + b)⁻¹) =
      -(b ^ 2 * (a ^ 2 - b ^ 2)⁻¹) * C ^ 2 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, show a + -1 * b = a - b by ring]
    field_simp
    linear_combination q
  have kk : -(b ^ 2 * (a ^ 2 - b ^ 2)⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 b0) (inv_ne_zero k0))
  have key := abs_mul_abs_rpow_half (p + -1) pr
  have uv := pr ▸ mul_ne_zero kk (pow_ne_zero 2 c0)
  have u0 := left_ne_zero_of_mul uv
  have v0 := right_ne_zero_of_mul uv
  have K3 := abs_rpow_ne kk ((p + -1) * 2⁻¹)
  have C3 := abs_rpow_ne c0 (p + -1)
  have e4 : (g * C) ^ (p + -1) = (g * C) ^ p / (g * C) := Real.rpow_sub_one T0 p
  generalize -1 * b * (a + -1 * b)⁻¹ + -1 * b * S * (a + -1 * b)⁻¹ = U at *
  generalize b * (a + b)⁻¹ + -1 * b * S * (a + b)⁻¹ = W at *
  have U3 := abs_rpow_ne u0 ((p + -1) * 2⁻¹)
  have W3 := abs_rpow_ne v0 ((p + -1) * 2⁻¹)
  have V := hF.2
  have V' := V.imp_right And.right
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [m0, p0, u0, v0, V, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · simp only [h1, h1', g0, c0, m0, p0, u0, v0, U3, W3, f0, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]
  · rw [mul_assoc f, key, e1]
    field_simp
  · rw [e4]
    generalize (g * C) ^ p = X
    generalize (a + b * S) ^ m = Y
    generalize |U| ^ ((p + -1) * 2⁻¹) = A at *
    generalize |W| ^ ((p + -1) * 2⁻¹) = B at *
    field_simp
  · simp only [c0, f0, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, ne_eq]

end OSR.Rubi
