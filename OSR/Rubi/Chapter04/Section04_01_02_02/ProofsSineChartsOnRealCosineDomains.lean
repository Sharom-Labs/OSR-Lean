module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section
noncomputable section

/-! # Sine charts for cosine and balanced affine powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

private theorem abs_power_on_cosine_chart {u p : ℝ}
    (hp : (∃ k : ℤ, p * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, p = k)
    (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : u ^ p = |u| ^ p := by
  rcases hp with he | hn
  · exact RealRule.rpow_even he
  · rw [abs_of_pos (RealRule.pos_of_not_int hn hu)]

/-- The cosine sign and the written sine chart, without selecting the affine power orders. -/
def rubi04_01_02_02Rule050CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain : CalculusRule := { rubi04_01_02_02Rule050CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_02Rule050CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:50"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .or (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (.nint (.var "p")),
      .ne (.var "f") (.int 0)] }

theorem rubi04_01_02_02Rule050CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule050CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : (∃ k : ℤ, env "p" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "p" = k := by
      have h := H₀ _ (List.mem_of_getElem? (i := 1) rfl)
      rcases h with he | hn
      · left
        simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using
          RealRule.exists_int_eval_eq_of_condition he
      · exact .inr (RealRule.not_exists_int_of_nint_condition hn)
    refine ⟨fun σ => env "a" ^ env "m" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v),
      fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule050CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain, rubi04_01_02_02Rule050CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have ha₀ : env "a" ≠ 0 := by
      intro ha
      have hb : env "b" = 0 := by nlinarith only [hq, ha, sq_nonneg (env "b")]
      have hz := hF.2.elim ne_of_gt And.left
      exact hz (by simp [ha, hb])
    have hpval := abs_power_on_cosine_chart hp hF.1.1
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1.elim (fun h => h.ne') fun h => h.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.one_add_sin_pos_and_one_sub_sin_pos hc hsc
    have r := RealRule.sqrt_mul_sqrt_eq_abs u₁ u₃
    have r₀ : √(1 + Real.sin (env "e" + env "f" * v)) * √(1 + -1 * Real.sin (env "e" + env "f" * v))
      ≠ 0 := r ▸ hc'.ne'
    obtain ⟨w₁, w₂, w₃⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc ha₀ hq
    have t₁ := Real.sqrt_pos.2 w₁
    have t₂ := Real.sqrt_pos.2 w₂
    have eX : env "a" + env "b" * Real.sin (env "e" + env "f" * v) = env "a" * (1 + env "b" * (env
      "a")⁻¹ * Real.sin (env "e" + env "f" * v)) := by field_simp
    have a₁ : 0 < env "a" ∨ env "a" ≠ 0 ∧ ∃ k : ℤ, env "m" = k := by
      rcases hF.2 with h | ⟨_, hm⟩
      · left
        rwa [eX, mul_pos_iff_of_pos_right w₁] at h
      · exact .inr ⟨ha₀, hm⟩
    have a₂ := a₁.elim (fun h => (Real.rpow_pos_of_pos h (env "m")).ne')
      (fun h => RealRule.rpow_ne_zero (.inl h.2) h.1)
    have hmul : (env "a" * (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v))) ^ env "m" =
      env "a" ^ env "m" * (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" := by
      rcases a₁ with ha | ⟨_, hm⟩
      · exact Real.mul_rpow ha.le w₁.le
      · exact RealRule.mul_rpow_of_int_exponent hm
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide), hE "m" (by decide) (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact le_of_lt (by assumption) | positivity, ?_⟩
      rw [mul_assoc (env "f"), r]
      generalize env "a" ^ env "m" = N at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · rw [hpval, eX, hmul, mul_assoc ((env "d" * Real.sin (env "e" +
      env "f" * v)) ^ env "n"), RealRule.rpow_add_half_mul_rpow_half_eq_abs w₁ w₂ hc w₃]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(M * T) * s₂

/-- The cosine sign and the written sine chart, without selecting the affine power orders. -/
def rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain : CalculusRule := { rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:51"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .or (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (.nint (.var "p")),
      .ne (.var "f") (.int 0), .ge (.var "a") (.int 0)] }

theorem rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : (∃ k : ℤ, env "p" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "p" = k := by
      have h := H₀ _ (List.mem_of_getElem? (i := 1) rfl)
      rcases h with he | hn
      · left
        simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using
          RealRule.exists_int_eval_eq_of_condition he
      · exact .inr (RealRule.not_exists_int_of_nint_condition hn)
    have ha_nonneg : 0 ≤ env "a" := by
      have h := H₀ _ (List.mem_of_getElem? (i := 3) rfl)
      have h' : 0 < env "a" ∨ env "a" = 0 := by
        simpa [evalWithPowers, FieldInterpretation.real] using h.2.2
      exact h'.elim le_of_lt (fun hz => hz.ge)
    refine ⟨fun σ => (env "a" ^ (env "p" + -1 * 2) * env "f" * env "a")⁻¹ * σ, fun v => Real.sin
      (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealCosineDomain, rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have ha₀ : env "a" ≠ 0 := by
      intro ha
      have hb : env "b" = 0 := by nlinarith only [hq, ha, sq_nonneg (env "b")]
      have hz := hF.2.elim ne_of_gt And.left
      exact hz (by simp [ha, hb])
    have hpval := abs_power_on_cosine_chart hp hF.1.1
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1.elim (fun h => h.ne') fun h => h.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have ha : 0 < env "a" := lt_of_le_of_ne ha_nonneg (Ne.symm ha₀)
    obtain ⟨w₁, _, _⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc ha₀ hq
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := by
      have h := mul_pos ha w₁
      convert h using 1
      field_simp
    obtain ⟨_, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    have p₃ : env "a" ^ (env "p" + -1 * 2) = env "a" ^ env "p" * (env "a" ^ 2)⁻¹ := by
      rw [neg_one_mul, ← sub_eq_add_neg, Real.rpow_sub ha, Real.rpow_two, div_eq_mul_inv]
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    rw [s₀, show env "m" + env "p" * 2⁻¹ + -1 * 2⁻¹ = env "m" + (env "p" + -1) * 2⁻¹ by ring, show
      env "p" * 2⁻¹ + -1 * 2⁻¹ = (env "p" + -1) * 2⁻¹ by ring]
    refine ⟨hc, fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "p" (by decide) (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | exact .inl (by assumption) | exact le_of_lt (by assumption) | positivity, ?_⟩
      rw [mul_assoc (env "a" ^ (env "p" + -1 * 2) * env "f"), t, p₃]
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · rw [hpval, p₃, mul_assoc ((env "d" * Real.sin (env "e" + env "f" * v)) ^ env
      "n"), RealRule.rpow_add_half_mul_rpow_half_eq_abs x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(M * T) * s₂

/-- The cosine sign and the written sine chart, without selecting the affine power orders. -/
def rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain : CalculusRule := { rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:84"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .or (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (.nint (.var "p")),
      .ne (.var "f") (.int 0)] }

theorem rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : (∃ k : ℤ, env "p" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "p" = k := by
      have h := H₀ _ (List.mem_of_getElem? (i := 1) rfl)
      rcases h with he | hn
      · left
        simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using
          RealRule.exists_int_eval_eq_of_condition he
      · exact .inr (RealRule.not_exists_int_of_nint_condition hn)
    refine ⟨fun σ => env "a" ^ env "m" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v),
      fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain, rubi04_01_02_02Rule087CosPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have ha₀ : env "a" ≠ 0 := by
      intro ha
      have hb : env "b" = 0 := by nlinarith only [hq, ha, sq_nonneg (env "b")]
      have hz := hF.1.2.elim ne_of_gt And.left
      exact hz (by simp [ha, hb])
    have hpval := abs_power_on_cosine_chart hp hF.1.1
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1.elim (fun h => h.ne') fun h => h.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.one_add_sin_pos_and_one_sub_sin_pos hc hsc
    have r := RealRule.sqrt_mul_sqrt_eq_abs u₁ u₃
    have r₀ : √(1 + Real.sin (env "e" + env "f" * v)) * √(1 + -1 * Real.sin (env "e" + env "f" * v))
      ≠ 0 := r ▸ hc'.ne'
    obtain ⟨w₁, w₂, w₃⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc ha₀ hq
    have t₁ := Real.sqrt_pos.2 w₁
    have t₂ := Real.sqrt_pos.2 w₂
    have eX : env "a" + env "b" * Real.sin (env "e" + env "f" * v) = env "a" * (1 + env "b" * (env
      "a")⁻¹ * Real.sin (env "e" + env "f" * v)) := by field_simp
    have a₁ : 0 < env "a" ∨ env "a" ≠ 0 ∧ ∃ k : ℤ, env "m" = k := by
      rcases hF.1.2 with h | ⟨_, hm⟩
      · left
        rwa [eX, mul_pos_iff_of_pos_right w₁] at h
      · exact .inr ⟨ha₀, hm⟩
    have a₂ := a₁.elim (fun h => (Real.rpow_pos_of_pos h (env "m")).ne')
      (fun h => RealRule.rpow_ne_zero (.inl h.2) h.1)
    have hmul : (env "a" * (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v))) ^ env "m" =
      env "a" ^ env "m" * (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" := by
      rcases a₁ with ha | ⟨_, hm⟩
      · exact Real.mul_rpow ha.le w₁.le
      · exact RealRule.mul_rpow_of_int_exponent hm
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide), hE "m" (by decide) (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact le_of_lt (by assumption) | positivity, ?_⟩
      rw [mul_assoc (env "f"), r]
      generalize env "a" ^ env "m" = N at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · rw [hpval, eX, hmul, RealRule.rpow_add_half_mul_rpow_half_eq_abs w₁ w₂ hc w₃]
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(M * T) * s₂

/-- The cosine sign and the written sine chart, without selecting the affine power orders. -/
def rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain : CalculusRule := { rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:85"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .or (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (.nint (.var "p")),
      .ne (.var "f") (.int 0), .ge (.var "a") (.int 0)] }

theorem rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : (∃ k : ℤ, env "p" * 2⁻¹ = k) ∨ ¬ ∃ k : ℤ, env "p" = k := by
      have h := H₀ _ (List.mem_of_getElem? (i := 1) rfl)
      rcases h with he | hn
      · left
        simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using
          RealRule.exists_int_eval_eq_of_condition he
      · exact .inr (RealRule.not_exists_int_of_nint_condition hn)
    have ha_nonneg : 0 ≤ env "a" := by
      have h := H₀ _ (List.mem_of_getElem? (i := 3) rfl)
      have h' : 0 < env "a" ∨ env "a" = 0 := by
        simpa [evalWithPowers, FieldInterpretation.real] using h.2.2
      exact h'.elim le_of_lt (fun hz => hz.ge)
    refine ⟨fun σ => (env "a" ^ (env "p" + -1 * 2) * env "f" * env "a")⁻¹ * σ, fun v => Real.sin
      (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealCosineDomain, rubi04_01_02_02Rule088CosPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have ha₀ : env "a" ≠ 0 := by
      intro ha
      have hb : env "b" = 0 := by nlinarith only [hq, ha, sq_nonneg (env "b")]
      have hz := hF.1.2.elim ne_of_gt And.left
      exact hz (by simp [ha, hb])
    have hpval := abs_power_on_cosine_chart hp hF.1.1
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1.elim (fun h => h.ne') fun h => h.1
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have ha : 0 < env "a" := lt_of_le_of_ne ha_nonneg (Ne.symm ha₀)
    obtain ⟨w₁, _, _⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc ha₀ hq
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := by
      have h := mul_pos ha w₁
      convert h using 1
      field_simp
    obtain ⟨_, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    have p₃ : env "a" ^ (env "p" + -1 * 2) = env "a" ^ env "p" * (env "a" ^ 2)⁻¹ := by
      rw [neg_one_mul, ← sub_eq_add_neg, Real.rpow_sub ha, Real.rpow_two, div_eq_mul_inv]
    have k₀ := (Real.rpow_pos_of_pos hc' (env "p")).ne'
    rw [s₀, show env "m" + env "p" * 2⁻¹ + -1 * 2⁻¹ = env "m" + (env "p" + -1) * 2⁻¹ by ring, show
      env "p" * 2⁻¹ + -1 * 2⁻¹ = (env "p" + -1) * 2⁻¹ by ring]
    refine ⟨hc, fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "p" (by decide) (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | exact .inl (by assumption) | exact le_of_lt (by assumption) | positivity, ?_⟩
      rw [mul_assoc (env "a" ^ (env "p" + -1 * 2) * env "f"), t, p₃]
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · rw [hpval, p₃, RealRule.rpow_add_half_mul_rpow_half_eq_abs x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -(M * T) * s₂

end OSR.Rubi
