module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedAbsoluteFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.5.1.2: substitutions with absolute values in the factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm_excluded_points_isolated_real (E : HeadInterpretation ℝ) : ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm.conditions rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm.body
    [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] := by
  have L := InterpretationLaws.realWithHeads E
  refine L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_
  slope_values [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm] at hc hF ⊢
  have h1 := L.fn.sq (env "e" + env "f" * x)
  have h2 := L.fn.csc_ne (env "e" + env "f" * x) (by tauto)
  have h3 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ h2) rfl
  have f0 : env "f" ≠ 0 := by tauto
  refine ⟨L.fn.cot_of _ h2, h3, fun h => ?_⟩
  rw [h]
  simpa using f0

theorem rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm_holds_real_with_heads_aux (E : HeadInterpretation ℝ) : SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm.conditions
    (undefinedAtZerosOf rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm.body [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]) rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm.result rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm.integrals rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm.substs := by
  have L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz ⊢
  slope_values [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm] at hc h0 hz ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.cot_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 hz ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) ≠ 0 := by tauto
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by
    intro h
    simp [h] at hz
  obtain ⟨θ, θ2, hθ⟩ := exists_sign_eventually_abs_eq_mul (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (cC.mul (cS.inv₀ s0')) (mul_ne_zero c0' (inv_ne_zero s0'))
  refine ⟨-1 * a ^ 2 * d * (f * √|a ^ 2| * θ)⁻¹, ((cS.eventually_ne s0').and ((cC.eventually_ne c0').and hθ)).mono fun x ⟨s0, c0, _, e2⟩ hF hz => ?_⟩
  have q := L.fn.sq (e + f * x)
  have g1 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  beta_reduce at s0 c0 e2
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
  have hXY : √|a + b * S⁻¹| * √|a + -1 * (b * S⁻¹)| = √|a ^ 2| * (θ * (C * S⁻¹)) := by
    rw [← e2]
    exact sqrt_abs_mul_sqrt_abs (by field_simp; grind)
  have hT : θ ≠ 0 := by rintro rfl; norm_num at θ2
  have f0 : f ≠ 0 := by first | exact hc.2 | exact hc.2.2 | exact hc.2.2.2 | exact hc.2.2.2.2 | tauto
  have w0 := mul_ne_zero c0 (inv_ne_zero s0)
  have a0 : a ≠ 0 := by tauto
  have kk0 : a ^ 2 ≠ 0 := pow_ne_zero 2 a0
  have hR : √|a ^ 2| * √|a ^ 2| = a ^ 2 := by rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg (sq_nonneg a)]
  have R0 := sqrt_abs_ne kk0
  have XY0 := hXY ▸ mul_ne_zero R0 (mul_ne_zero hT w0)
  have X0 := left_ne_zero_of_mul XY0
  have Y0 := right_ne_zero_of_mul XY0
  have V1 := hF.1.2
  rw [show √(a + b * S⁻¹) = √|a + b * S⁻¹| by rw [abs_of_nonneg V1]]
  have D0 : 0 < d * S⁻¹ ∨ d * S⁻¹ ≠ 0 ∧ ∃ j : ℤ, n = j := by first | exact hF.2.2 | exact hF.1.1.2
  have D1 := real_power_condition_add_int (-1) D0
  rw [Int.cast_neg, Int.cast_one] at D1
  have D2 := D1.imp_right And.right
  have T0 := base_ne_zero_of_rpow_defined D0
  have g0 := left_ne_zero_of_mul T0
  have e4 : (d * S⁻¹) ^ (n + -1) = (d * S⁻¹) ^ n / (d * S⁻¹) := Real.rpow_sub_one T0 n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s0, g1, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · simp only [s0, f0, c0, g1, X0, Y0, V1, D1, D2, g0, abs_nonneg, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · simp only [s0, f0, c0, g1, X0, Y0, V1, D1, D2, g0, abs_nonneg, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · rw [mul_assoc f, hXY]
    field_simp
  · rw [e4]
    generalize (d * S⁻¹) ^ n = P0
    generalize √|a + b * S⁻¹| = X at *
    generalize √|a + -1 * (b * S⁻¹)| = Y at *
    generalize √|a ^ 2| = R at *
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

/-- Over ℝ, away from the zeros of the cotangent. -/
theorem rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm.heads rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_one_excluded_expression ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm.heads]) fun E =>
    ⟨rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm_excluded_points_isolated_real E, rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionRealForm_holds_real_with_heads_aux E⟩

theorem rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm_excluded_points_isolated_real (E : HeadInterpretation ℝ) : ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm.conditions rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm.body
    [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] := by
  have L := InterpretationLaws.realWithHeads E
  refine L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_
  slope_values [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm] at hc hF ⊢
  have h1 := L.fn.sq (env "e" + env "f" * x)
  have h2 := L.fn.csc_ne (env "e" + env "f" * x) (by tauto)
  have h3 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ h2) rfl
  have f0 : env "f" ≠ 0 := by tauto
  refine ⟨L.fn.cot_of _ h2, h3, fun h => ?_⟩
  rw [h]
  simpa using f0

theorem rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm_holds_real_with_heads_aux (E : HeadInterpretation ℝ) : SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm.conditions
    (undefinedAtZerosOf rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm.body [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]) rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm.result rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm.integrals rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm.substs := by
  have L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz ⊢
  slope_values [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm] at hc h0 hz ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.cot_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 hz ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) ≠ 0 := by tauto
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by
    intro h
    simp [h] at hz
  obtain ⟨θ, θ2, hθ⟩ := exists_sign_eventually_abs_eq_mul (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (cC.mul (cS.inv₀ s0')) (mul_ne_zero c0' (inv_ne_zero s0'))
  refine ⟨-1 * a ^ 2 * d * (f * √|a ^ 2| * θ)⁻¹, ((cS.eventually_ne s0').and ((cC.eventually_ne c0').and hθ)).mono fun x ⟨s0, c0, _, e2⟩ hF hz => ?_⟩
  have q := L.fn.sq (e + f * x)
  have g1 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  beta_reduce at s0 c0 e2
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
  have hXY : √|a + b * S⁻¹| * √|a + -1 * (b * S⁻¹)| = √|a ^ 2| * (θ * (C * S⁻¹)) := by
    rw [← e2]
    exact sqrt_abs_mul_sqrt_abs (by field_simp; grind)
  have hT : θ ≠ 0 := by rintro rfl; norm_num at θ2
  have f0 : f ≠ 0 := by first | exact hc.2 | exact hc.2.2 | exact hc.2.2.2 | exact hc.2.2.2.2 | tauto
  have w0 := mul_ne_zero c0 (inv_ne_zero s0)
  have a0 : a ≠ 0 := by
    rintro rfl
    have b0 : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination -hc.1)
    subst b0
    simp at hF
  have kk0 : a ^ 2 ≠ 0 := pow_ne_zero 2 a0
  have hR : √|a ^ 2| * √|a ^ 2| = a ^ 2 := by rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg (sq_nonneg a)]
  have R0 := sqrt_abs_ne kk0
  have XY0 := hXY ▸ mul_ne_zero R0 (mul_ne_zero hT w0)
  have X0 := left_ne_zero_of_mul XY0
  have Y0 := right_ne_zero_of_mul XY0
  have D0 : 0 < d * S⁻¹ ∨ d * S⁻¹ ≠ 0 ∧ ∃ j : ℤ, n = j := by first | exact hF.2.2 | exact hF.1.1.2
  have D1 := real_power_condition_add_int (-1) D0
  rw [Int.cast_neg, Int.cast_one] at D1
  have D2 := D1.imp_right And.right
  have T0 := base_ne_zero_of_rpow_defined D0
  have g0 := left_ne_zero_of_mul T0
  have e4 : (d * S⁻¹) ^ (n + -1) = (d * S⁻¹) ^ n / (d * S⁻¹) := Real.rpow_sub_one T0 n
  have W0 := hF.1.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s0, g1, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · simp only [s0, f0, c0, g1, X0, Y0, D1, D2, g0, W0, abs_nonneg, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · simp only [s0, f0, c0, g1, X0, Y0, D1, D2, g0, W0, abs_nonneg, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · rw [mul_assoc f, hXY]
    field_simp
  · rw [e4]
    generalize (a + b * S⁻¹) ^ m = P0
    generalize (d * S⁻¹) ^ n = P1
    generalize √|a + b * S⁻¹| = X at *
    generalize √|a + -1 * (b * S⁻¹)| = Y at *
    generalize √|a ^ 2| = R at *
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

/-- Over ℝ, away from the zeros of the cotangent. -/
theorem rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm.heads rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_one_excluded_expression ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm.heads]) fun E =>
    ⟨rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm_excluded_points_isolated_real E, rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionRealForm_holds_real_with_heads_aux E⟩

theorem rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm_excluded_points_isolated_real (E : HeadInterpretation ℝ) : ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm.conditions rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm.body
    [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] := by
  have L := InterpretationLaws.realWithHeads E
  refine L.excludedPointsAreIsolated_of_derivative_ne_zero_at_zeros _ (by rfl) fun env hc x hF => ?_
  slope_values [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm] at hc hF ⊢
  have h1 := L.fn.sq (env "e" + env "f" * x)
  have h2 := L.fn.csc_ne (env "e" + env "f" * x) (by tauto)
  have h3 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ h2) rfl
  have f0 : env "f" ≠ 0 := by tauto
  refine ⟨L.fn.cot_of _ h2, h3, fun h => ?_⟩
  rw [h]
  simpa using f0

theorem rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm_holds_real_with_heads_aux (E : HeadInterpretation ℝ) : SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm.conditions
    (undefinedAtZerosOf rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm.body [(.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]) rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm.result rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm.integrals rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm.substs := by
  have L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (L.restrictedIntegrandHasValueAndPowers_away_from_zeros _ _ _) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz ⊢
  slope_values [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm] at hc h0 hz ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [root_two_defined_iff_nonneg_withHeadInterpretation, root_two_eq_sqrt_withHeadInterpretation, L.fn.cot_eq, L.fn.csc_eq,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl,
    show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .cot u ↔ (FieldInterpretation.real.withHeadInterpretation E).sin u ≠ 0 from fun _ => Iff.rfl,
    abs_pos, ne_eq, abs_eq_zero, abs_nonneg, true_and, and_true] at hc h0 hz ⊢
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  have s0' : (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * t) ≠ 0 := by tauto
  have c0' : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * t) ≠ 0 := by
    intro h
    simp [h] at hz
  obtain ⟨θ, θ2, hθ⟩ := exists_sign_eventually_abs_eq_mul (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x))⁻¹) (cC.mul (cS.inv₀ s0')) (mul_ne_zero c0' (inv_ne_zero s0'))
  refine ⟨-1 * (f * √|1| * θ)⁻¹, ((cS.eventually_ne s0').and ((cC.eventually_ne c0').and hθ)).mono fun x ⟨s0, c0, _, e2⟩ hF hz => ?_⟩
  have q := L.fn.sq (e + f * x)
  have g1 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  beta_reduce at s0 c0 e2
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at *
  have hXY : √|1 + S⁻¹| * √|1 + -1 * S⁻¹| = √|1| * (θ * (C * S⁻¹)) := by
    rw [← e2]
    exact sqrt_abs_mul_sqrt_abs (by field_simp; grind)
  have hT : θ ≠ 0 := by rintro rfl; norm_num at θ2
  have f0 : f ≠ 0 := by first | exact hc.2 | exact hc.2.2 | exact hc.2.2.2 | exact hc.2.2.2.2 | tauto
  have w0 := mul_ne_zero c0 (inv_ne_zero s0)
  have kk0 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hR : √|(1 : ℝ)| * √|(1 : ℝ)| = 1 := by simp
  have R0 := sqrt_abs_ne kk0
  have XY0 := hXY ▸ mul_ne_zero R0 (mul_ne_zero hT w0)
  have X0 := left_ne_zero_of_mul XY0
  have Y0 := right_ne_zero_of_mul XY0
  have W0 := hF.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [s0, g1, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · simp only [s0, f0, c0, g1, X0, Y0, W0, abs_nonneg, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · simp only [s0, f0, c0, g1, X0, Y0, W0, abs_nonneg, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]
  · rw [mul_assoc f, hXY]
    field_simp
  · skip
    generalize (a + b * S⁻¹) ^ m = P0
    generalize √|1 + S⁻¹| = X at *
    generalize √|1 + -1 * S⁻¹| = Y at *
    generalize √|1| = R at *
    obtain rfl : Y = R * (θ * (C * S⁻¹)) / X := by
      rw [← hXY]
      field_simp
    skip
    rcases mul_self_eq_one_iff.1 θ2 with rfl | rfl
    · field_simp
      try first | ring1 | grind
    · field_simp
      try first | ring1 | grind
  · simp only [s0, c0, f0, true_or, or_true, true_and, and_true, and_self, not_false_eq_true, mul_eq_zero, or_false, false_or, not_or, inv_eq_zero, neg_eq_zero, one_ne_zero, ne_eq]

/-- Over ℝ, away from the zeros of the cotangent. -/
theorem rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm.heads rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_one_excluded_expression ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm.heads]) fun E =>
    ⟨rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm_excluded_points_isolated_real E, rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionRealForm_holds_real_with_heads_aux E⟩

end OSR.Rubi
