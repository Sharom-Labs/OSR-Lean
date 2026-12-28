module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsBalancedSineCoordinateSubstitutions
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section

noncomputable section

/-! # Sine-coordinate substitutions without selectors on the power orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

/-- The linear factor is balanced; the unchanged power needs no order selection. -/
def rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitutionWithWrittenDenominators : CalculusRule := { rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitution with
    id := "integration.rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitutionWithWrittenDenominators"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:22"
    conditions := [.eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "c") (.int 0)] }

noncomputable def rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitutionWithWrittenDenominators.heads : List HeadSemantics := rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitution.heads

theorem rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitutionWithWrittenDenominators_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitutionWithWrittenDenominators.heads rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitutionWithWrittenDenominators .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitutionWithWrittenDenominators.heads, rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have hc₀ : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "c") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hq : env "c" ^ 2 + -1 * env "d" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    refine ⟨hf₀, fun σ => env "c" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitutionWithWrittenDenominators, rubi04_01_02_01Rule022PowerOfLinearInSinTimesLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.one_add_sin_pos_and_one_sub_sin_pos hc hsc
    have r := RealRule.sqrt_mul_sqrt_eq_abs u₁ u₃
    have r₀ : √(1 + Real.sin (env "e" + env "f" * v)) * √(1 + -1 * Real.sin (env "e" + env "f" * v))
      ≠ 0 := r ▸ hc'.ne'
    obtain ⟨w₁, w₂, w₃⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc hc₀ hq
    have t₁ := Real.sqrt_pos.2 w₁
    have t₂ := Real.sqrt_pos.2 w₂
    have t := RealRule.sqrt_mul_sqrt_eq_abs w₁ w₃
    have t₃ := Real.mul_self_sqrt w₁.le
    have eX : env "c" + env "d" * Real.sin (env "e" + env "f" * v) = env "c" * (√(1 + env "d" * (env
      "c")⁻¹ * Real.sin (env "e" + env "f" * v)) * √(1 + env "d" * (env "c")⁻¹ * Real.sin (env "e" +
      env "f" * v))) := by
      rw [t₃]
      field_simp
    rw [s₀, eX]
    refine ⟨fun E hE hx => ?_, by
        constructorm* _ ∧ _ <;>
          first | assumption | exact le_of_lt (by assumption) | positivity, _, hD, hf₁, ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide)]
      refine ⟨by
        constructorm* _ ∧ _ <;>
          first | exact le_of_lt (by assumption) | positivity, ?_⟩
      rw [mul_assoc (env "f"), r]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = T at *
      generalize √(1 + env "d" * (env "c")⁻¹ * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(1 + -1 * env "d" * (env "c")⁻¹ * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      rw [← t]
      field_simp
      linear_combination -T * s₂⟩

/-- Allow every order compatible with the written sine-coordinate result. -/
def rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitutionWithWrittenDenominators : CalculusRule := { rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitutionWithWrittenDenominators"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:51"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitutionWithWrittenDenominators.heads : List HeadSemantics := rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitution.heads

theorem rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitutionWithWrittenDenominators_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitutionWithWrittenDenominators.heads rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitutionWithWrittenDenominators .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitutionWithWrittenDenominators.heads, rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    refine ⟨hf₀, fun σ => env "a" ^ env "m" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f"
      * v), fun v hc hF => ?_⟩
    dsimp only [rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitutionWithWrittenDenominators, rubi04_01_02_01Rule051TwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.one_add_sin_pos_and_one_sub_sin_pos hc hsc
    have r := RealRule.sqrt_mul_sqrt_eq_abs u₁ u₃
    have r₀ : √(1 + Real.sin (env "e" + env "f" * v)) * √(1 + -1 * Real.sin (env "e" + env "f" * v))
      ≠ 0 := r ▸ hc'.ne'
    have ha₀ : env "a" ≠ 0 := by
      intro h
      have hb : env "b" = 0 := by nlinarith
      exact (hF.1.elim ne_of_gt And.left) (by rw [h, hb, zero_mul, add_zero])
    obtain ⟨w₁, w₂, w₃⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc ha₀ hq
    have t₁ := Real.sqrt_pos.2 w₁
    have t₂ := Real.sqrt_pos.2 w₂
    have t := RealRule.sqrt_mul_sqrt_eq_abs w₁ w₃
    have t₃ := Real.mul_self_sqrt w₁.le
    have eX : env "a" + env "b" * Real.sin (env "e" + env "f" * v) = env "a" * (1 + env "b" * (env
      "a")⁻¹ * Real.sin (env "e" + env "f" * v)) := by field_simp
    have hm : (∃ k : ℤ, env "m" = k) ∨ 0 < env "a" := by
      rcases hF.1 with h | h
      · rw [eX] at h
        exact .inr (pos_of_mul_pos_left h w₁.le)
      · exact .inl h.2
    have a₁ := RealRule.pos_or_ne_zero_and_int hm ha₀
    have a₂ := RealRule.rpow_ne_zero hm ha₀
    rw [s₀, eX, RealRule.mul_rpow_of_int_or_pos hm w₁, RealRule.rpow_sub_half_eq_div_sqrt w₁]
    refine ⟨fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity, _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide), hE "m" (by decide) (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact le_of_lt (by assumption) |
            positivity, ?_⟩
      rw [mul_assoc (env "f"), r]
      generalize env "a" ^ env "m" = N at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize env "a" ^ env "m" = N at *
      generalize (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize √(1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(1 + -1 * env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      rw [← t]
      field_simp
      linear_combination -(M * T) * s₂⟩

/-- Allow every order compatible with the written sine-coordinate result. -/
def rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionWithDefinedScale : CalculusRule := { rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution with
    id := "integration.rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionWithDefinedScale"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:52"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0),
      .ge (.var "a") (.int 0),
      .or (.int (.var "n")) (.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0))] }

noncomputable def rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionWithDefinedScale.heads : List HeadSemantics := rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution.heads

theorem rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionWithDefinedScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionWithDefinedScale.heads rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionWithDefinedScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionWithDefinedScale.heads, rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have haNonneg : 0 < env "a" ∨ env "a" = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using
        (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ : (∃ k : ℤ, env "n" = k) ∨ 0 < env "d" * (env "b")⁻¹ := by
      rcases H₀ _ (List.mem_of_getElem? (i := 3) rfl) with h | h
      · exact .inl (RealRule.exists_int_eval_eq_of_condition h)
      · right
        simp only [ConditionHoldsWithPowers, evalWithPowers, FieldInterpretation.real, RealRule.real_extension_pow_eq_rpow,
          Int.cast_neg, Int.cast_one, Real.rpow_neg_one, Int.cast_zero] at h
        exact h.2.2
    refine ⟨hf₀, fun σ => -env "b" * (env "d" * (env "b")⁻¹) ^ env "n" * (env "f" * env "a")⁻¹ * σ,
      fun v => env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v), fun v hc hF => ?_⟩
    dsimp only [rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitutionWithDefinedScale, rubi04_01_02_01Rule052PowerOfLinearInSinTimesSinPowerSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have ha₀ : env "a" ≠ 0 := by
      intro h
      have hb : env "b" = 0 := by nlinarith
      exact (hF.1.elim ne_of_gt And.left) (by rw [h, hb, zero_mul, add_zero])
    have hb₀ : env "b" ≠ 0 := by
      intro hb
      exact ha₀ (by nlinarith)
    have x₁ := sine_radicand_pos (haNonneg.resolve_right ha₀) hc hsc hq
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    have eS : env "d" * Real.sin (env "e" + env "f" * v) = env "d" * (env "b")⁻¹ * (env "b" *
      Real.sin (env "e" + env "f" * v)) := by field_simp
    have hd0 := left_ne_zero_of_mul (hF.2.elim ne_of_gt And.left)
    have hδ₀ := mul_ne_zero hd0 (inv_ne_zero hb₀)
    have k₁ : 0 < env "b" * Real.sin (env "e" + env "f" * v) ∨ env "b" * Real.sin (env "e" + env "f" * v)
        ≠ 0 ∧ ∃ k : ℤ, env "n" = k := by
      have h := hF.2
      rw [eS] at h
      rcases hδ with hn | hp
      · exact .inr ⟨right_ne_zero_of_mul (h.elim ne_of_gt And.left), hn⟩
      · exact h.imp (fun h => (mul_pos_iff_of_pos_left hp).1 h) fun h => ⟨right_ne_zero_of_mul h.1, h.2⟩
    have k₂ := RealRule.rpow_ne_zero hδ hδ₀
    have k₃ := RealRule.pos_or_ne_zero_and_int hδ hδ₀
    have eD := (RealRule.mul_rpow k₃ k₁).2
    have e₁ : env "a" + -1 * (env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = env "b" *
      Real.sin (env "e" + env "f" * v) := by ring
    have e₂ : 2 * env "a" + -1 * (env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = env
      "a" + env "b" * Real.sin (env "e" + env "f" * v) := by ring
    rw [s₀, e₁, e₂, RealRule.rpow_sub_half_eq_div_sqrt x₁, eS, eD]
    refine ⟨fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity, _, (hD.const_mul (-1 * env "b")).const_add (env "a"),
              mul_ne_zero (by simpa using hb₀) hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "d" (by decide) (by
      decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by decide), hE "n" (by decide)
      (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact le_of_lt (by assumption) |
            positivity, ?_⟩
      rw [mul_assoc (env "f"), t]
      generalize (env "d" * (env "b")⁻¹) ^ env "n" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · generalize (env "d" * (env "b")⁻¹) ^ env "n" = Q at *
      generalize (env "b" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination (M * T * env "a") * t - (M * T * A * env "b" ^ 2) * s₂ + (M * T * A) * hq⟩

end OSR.Rubi
