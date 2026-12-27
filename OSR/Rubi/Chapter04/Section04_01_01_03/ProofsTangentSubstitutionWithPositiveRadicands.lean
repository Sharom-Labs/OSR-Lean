module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section

/-! # Tangent substitution with positive conjugate sine radicands -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- State the real radicand sign directly, allowing integral as well as fractional m. -/
def rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionWithPositiveRadicands : CalculusRule :=
  { rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitution with
    id := "integration.rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionWithPositiveRadicands"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:14"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))),
      .ne (.var "f") (.int 0),
      .gt (.var "a") (.int 0)] }

theorem rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionWithPositiveRadicands_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionWithPositiveRadicands .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f")
      (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    have ha : 0 < env "a" := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using
        (H₀ _ (List.mem_of_getElem? (i := 3) rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using
        (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
    have hb₀ : env "b" ≠ 0 := by
      intro h
      rw [h, zero_pow two_ne_zero, mul_zero, add_zero] at hq
      exact (pow_ne_zero 2 ha.ne') hq
    have hp : ∃ k : ℤ, env "p" * 2⁻¹ = k := by
      simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using
        RealRule.exists_int_eval_eq_of_condition (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "a" * σ * (env "b" * env "f")⁻¹, fun v => env "b" * Real.sin (env "e" + env
      "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionWithPositiveRadicands, rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have hsabs : |Real.sin (env "e" + env "f" * v)| < 1 := by
      rw [abs_lt]
      have hcc := sq_pos_of_ne_zero hc
      constructor <;> nlinarith
    have hbabs : |env "b"| = env "a" := by
      rw [← abs_of_pos ha]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith)
    have hbs : |env "b" * Real.sin (env "e" + env "f" * v)| < env "a" := by
      rw [abs_mul, hbabs]
      simpa using (mul_lt_mul_of_pos_left hsabs ha)
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := by
      linarith [(abs_lt.mp hbs).1]
    obtain ⟨_, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha.ne' hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha.ne' hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    have hs : Real.sin (env "e" + env "f" * v) ≠ 0 := left_ne_zero_of_mul (hF.1.2.elim (fun h =>
      h.ne') fun h => h.1)
    have hp' : ∃ k : ℤ, env "p" = k := hp.imp' (2 * ·) fun k h => by push_cast; linarith
    have k₁ : 0 < env "b" * Real.sin (env "e" + env "f" * v) ∨ env "b" * Real.sin (env "e" + env "f"
      * v) ≠ 0 ∧ ∃ k : ℤ, env "p" = k := .inr ⟨mul_ne_zero hb₀ hs, hp'⟩
    have eb : env "b" ^ env "p" = env "a" ^ env "p" := by
      rw [RealRule.rpow_even hp, RealRule.rpow_even (u := env "a") hp, (sq_eq_sq_iff_abs_eq_abs _
        _).1 (show env "b" ^ 2 = env "a" ^ 2 by linarith)]
    have ei : (Real.cos (env "e" + env "f" * v))⁻¹ ^ env "p" = (|Real.cos (env "e" + env "f" * v)| ^
      env "p")⁻¹ := by
      rw [RealRule.rpow_even hp, abs_inv, Real.inv_rpow (abs_nonneg _)]
    have e₁ : env "a" + -1 * (env "b" * Real.sin (env "e" + env "f" * v)) = env "a" + -1 * env "b" *
      Real.sin (env "e" + env "f" * v) := by ring
    have e₃ : (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ (env "m" + -1 * (env "p" + 1)
      * 2⁻¹) = (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" * ((env "a" + env
      "b" * Real.sin (env "e" + env "f" * v)) ^ ((env "p" + 1) * 2⁻¹))⁻¹ := by
      rw [← Real.rpow_neg x₁.le, ← Real.rpow_add x₁]
      ring_nf
    have e₄ : ((env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ ((env "p" + 1) * 2⁻¹))⁻¹ *
      ((env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) ^ ((env "p" + 1) * 2⁻¹))⁻¹ = (env
      "a" ^ env "p" * |Real.cos (env "e" + env "f" * v)| ^ env "p" * (env "a" * |Real.cos (env "e" +
      env "f" * v)|))⁻¹ := by
      rw [← mul_inv, RealRule.rpow_half_add_one x₁ x₂ hac x₃, p₁, x₄]
    have q₁ := (Real.rpow_pos_of_pos x₂ ((env "p" + 1) * 2⁻¹)).ne'
    rw [s₀, e₁]
    refine ⟨hc, fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;> first | assumption | exact .inl (by assumption),
      _, hD.const_mul (env "b"), mul_ne_zero hb₀ hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;> first | exact le_of_lt (by assumption) | positivity, ?_⟩
      rw [t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      exact s₂.symm
    · rw [RealRule.mul_rpow_of_int_exponent hp', RealRule.mul_rpow_of_int_exponent hp', ei, eb, e₃]
      rw [show ∀ B M U W Z : ℝ, B * (M * U) * W * Z = B * M * (U * W) * Z from fun _ _ _ _ _ => by
        ring, e₄]
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize (Real.sin (env "e" + env "f" * v)) ^ env "p" = B at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(B * M) * s₂

end OSR.Rubi
