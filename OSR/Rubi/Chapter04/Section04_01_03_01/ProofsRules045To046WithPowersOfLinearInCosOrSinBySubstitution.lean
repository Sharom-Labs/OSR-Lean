module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules of 1.1.3 and 4.1.3 with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionNondegenerate .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .sin (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 4)
      rfl))
    have ha : 0 < env "a" := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _ (List.mem_of_getElem? (i := 11) rfl))
    have hc₁ : 0 < env "c" := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _ (List.mem_of_getElem? (i := 12) rfl))
    refine ⟨fun σ => -√(env "a" * env "c") * (env "f")⁻¹ * σ, fun v => Real.cos (env "e" + env "f" *
      v), fun v hF => ?_⟩
    dsimp only [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionNondegenerate, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have h₀ : env "b" * env "c" + env "a" * env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    have h₁ : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
    have hbd : env "b" * env "d" = -(env "a" * env "c") := mul_left_cancel₀ ha.ne' (by
      linear_combination env "b" * h₀ + env "c" * h₁)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD : HasStrictDerivAt (fun w => Real.cos (env "e" + env "f" * w)) (-Real.sin (env "e" + env
      "f" * v) * env "f") v :=
      ((Real.hasStrictDerivAt_cos _).comp v (((hasStrictDerivAt_id v).const_mul (env "f")).const_add
        (env "e"))).congr_deriv
        (by simp)
    obtain ⟨⟨k₁, k₂⟩, k₃⟩ := hF
    have x₀ : (env "a" + env "b" * Real.cos (env "e" + env "f" * v)) * (env "c" + env "d" * Real.cos
      (env "e" + env "f" * v)) =
        env "a" * env "c" * Real.sin (env "e" + env "f" * v) ^ 2 := by
      linear_combination Real.cos (env "e" + env "f" * v) * h₀ + Real.cos (env "e" + env "f" * v) ^
        2 * hbd - env "a" * env "c" * hsc
    have hC := abs_le.1 (Real.abs_cos_le_one (env "e" + env "f" * v))
    have x₁ : 0 < env "a" + env "b" * Real.cos (env "e" + env "f" * v) := by
      refine lt_of_le_of_ne ?_ (Ne.symm (k₁.elim (fun h => h.ne') fun h => h.1))
      nlinarith [sq_nonneg (env "b" * Real.cos (env "e" + env "f" * v)), (abs_le.1
        (abs_le_of_sq_le_sq (a := env "b" * Real.cos (env "e" + env "f" * v)) (b := env "a") (by
        nlinarith [sq_nonneg (env "a" * Real.sin (env "e" + env "f" * v))]) ha.le)).1]
    have x₂ : 0 < env "c" + env "d" * Real.cos (env "e" + env "f" * v) := by
      have : 0 ≤ (env "a" + env "b" * Real.cos (env "e" + env "f" * v)) * (env "c" + env "d" *
        Real.cos (env "e" + env "f" * v)) := by
        rw [x₀]
        positivity
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right this x₁) (Ne.symm (k₂.elim (fun h => h.ne')
        fun h => h.1))
    have hc : Real.sin (env "e" + env "f" * v) ≠ 0 := fun h => (mul_pos x₁ x₂).ne' (by
      rw [x₀, h]
      ring)
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have t : √(env "a" + env "b" * Real.cos (env "e" + env "f" * v)) * √(env "c" + env "d" *
      Real.cos (env "e" + env "f" * v)) =
        √(env "a" * env "c") * |Real.sin (env "e" + env "f" * v)| := by
      rw [← Real.sqrt_mul x₁.le, x₀, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    have t₁ := (Real.sqrt_pos.2 x₁).ne'
    have t₂ := (Real.sqrt_pos.2 x₂).ne'
    have hc' := abs_pos.2 hc
    rw [s₀, RealRule.rpow_sub_half_eq_div_sqrt x₁, RealRule.rpow_sub_half_eq_div_sqrt x₂]
    refine ⟨hc, fun E hE hx => ?_, ⟨⟨.inl x₁, .inl x₂⟩, k₃⟩, _, hD, mul_ne_zero (neg_ne_zero.2 hc)
      hf₀, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide) (by
      decide), hE "d" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
      (by decide)]
      refine ⟨⟨⟨x₁.le, x₂.le⟩, mul_ne_zero hf₀ hc⟩, ?_⟩
      rw [mul_assoc (-1 : ℝ), t]
      generalize |Real.sin (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination s₂
    · generalize (env "a" + env "b" * Real.cos (env "e" + env "f" * v)) ^ env "m" = X' at *
      generalize (env "c" + env "d" * Real.cos (env "e" + env "f" * v)) ^ env "n" = Z' at *
      generalize (env "A" + env "B" * Real.cos (env "e" + env "f" * v)) ^ env "p" = T at *
      generalize √(env "a" + env "b" * Real.cos (env "e" + env "f" * v)) = X at *
      generalize √(env "c" + env "d" * Real.cos (env "e" + env "f" * v)) = Z at *
      generalize √(env "a" * env "c") = W at *
      generalize |Real.sin (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination (X' * Z' * T) * t - (X' * Z' * T * W * A) * s₂

theorem rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionNondegenerate .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 4)
      rfl))
    have ha : 0 < env "a" := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _ (List.mem_of_getElem? (i := 11) rfl))
    have hc₁ : 0 < env "c" := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _ (List.mem_of_getElem? (i := 12) rfl))
    refine ⟨fun σ => √(env "a" * env "c") * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" *
      v), fun v hF => ?_⟩
    dsimp only [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionNondegenerate, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have h₀ : env "b" * env "c" + env "a" * env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    have h₁ : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
    have hbd : env "b" * env "d" = -(env "a" * env "c") := mul_left_cancel₀ ha.ne' (by
      linear_combination env "b" * h₀ + env "c" * h₁)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD : HasStrictDerivAt (fun w => Real.sin (env "e" + env "f" * w)) (Real.cos (env "e" + env "f" * v) *
      env "f") v :=
      ((Real.hasStrictDerivAt_sin _).comp v (((hasStrictDerivAt_id v).const_mul (env "f")).const_add
        (env "e"))).congr_deriv
        (by simp)
    obtain ⟨⟨k₁, k₂⟩, k₃⟩ := hF
    have x₀ : (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) * (env "c" + env "d" * Real.sin
      (env "e" + env "f" * v)) =
        env "a" * env "c" * Real.cos (env "e" + env "f" * v) ^ 2 := by
      linear_combination Real.sin (env "e" + env "f" * v) * h₀ + Real.sin (env "e" + env "f" * v) ^
        2 * hbd - env "a" * env "c" * hsc
    have hC := abs_le.1 (Real.abs_sin_le_one (env "e" + env "f" * v))
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := by
      refine lt_of_le_of_ne ?_ (Ne.symm (k₁.elim (fun h => h.ne') fun h => h.1))
      nlinarith [sq_nonneg (env "b" * Real.sin (env "e" + env "f" * v)), (abs_le.1
        (abs_le_of_sq_le_sq (a := env "b" * Real.sin (env "e" + env "f" * v)) (b := env "a") (by
        nlinarith [sq_nonneg (env "a" * Real.cos (env "e" + env "f" * v))]) ha.le)).1]
    have x₂ : 0 < env "c" + env "d" * Real.sin (env "e" + env "f" * v) := by
      have : 0 ≤ (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) * (env "c" + env "d" *
        Real.sin (env "e" + env "f" * v)) := by
        rw [x₀]
        positivity
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right this x₁) (Ne.symm (k₂.elim (fun h => h.ne')
        fun h => h.1))
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := fun h => (mul_pos x₁ x₂).ne' (by
      rw [x₀, h]
      ring)
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have t : √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) * √(env "c" + env "d" *
      Real.sin (env "e" + env "f" * v)) =
        √(env "a" * env "c") * |Real.cos (env "e" + env "f" * v)| := by
      rw [← Real.sqrt_mul x₁.le, x₀, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    have t₁ := (Real.sqrt_pos.2 x₁).ne'
    have t₂ := (Real.sqrt_pos.2 x₂).ne'
    have hc' := abs_pos.2 hc
    rw [s₀, RealRule.rpow_sub_half_eq_div_sqrt x₁, RealRule.rpow_sub_half_eq_div_sqrt x₂]
    refine ⟨hc, fun E hE hx => ?_, ⟨⟨.inl x₁, .inl x₂⟩, k₃⟩, _, hD, mul_ne_zero hc hf₀, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide) (by
      decide), hE "d" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
      (by decide)]
      refine ⟨⟨⟨x₁.le, x₂.le⟩, mul_ne_zero hf₀ hc⟩, ?_⟩
      rw [t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      first | linear_combination s₂ | linear_combination -s₂
    · generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = X' at *
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = Z' at *
      generalize (env "A" + env "B" * Real.sin (env "e" + env "f" * v)) ^ env "p" = T at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "c" + env "d" * Real.sin (env "e" + env "f" * v)) = Z at *
      generalize √(env "a" * env "c") = W at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination (X' * Z' * T) * t - (X' * Z' * T * W * A) * s₂

end

end OSR.Rubi
