module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section

noncomputable section

/-! # Sine-coordinate substitutions with balanced conjugate radicands -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

/-- On a cosine chart, a positive balanced coefficient makes the sine radicand positive. -/
theorem sine_radicand_pos {a b z : ℝ} (ha : 0 < a) (hc : Real.cos z ≠ 0)
    (hsc : Real.sin z ^ 2 + Real.cos z ^ 2 = 1) (hq : a ^ 2 + -1 * b ^ 2 = 0) :
    0 < a + b * Real.sin z := by
  have hs : |Real.sin z| < 1 := by
    rw [abs_lt]
    have hcc := sq_pos_of_ne_zero hc
    constructor <;> nlinarith
  have hbabs : |b| = a := by
    rw [← abs_of_pos ha]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by linarith)
  have hs' : |b * Real.sin z| < a := by
    rw [abs_mul, hbabs]
    simpa using mul_lt_mul_of_pos_left hs ha
  linarith [(abs_lt.mp hs').1]

/-- The sine coordinate only needs the balance and the written real radicands and divisors. -/
def rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitutionWithWrittenDenominators : CalculusRule := { rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitutionWithWrittenDenominators"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:43"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "a") (.int 0)] }

noncomputable def rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitutionWithWrittenDenominators.heads : List HeadSemantics := rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution.heads

theorem rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitutionWithWrittenDenominators_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitutionWithWrittenDenominators.heads rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitutionWithWrittenDenominators .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitutionWithWrittenDenominators.heads, rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    refine ⟨hf₀, fun σ => env "a" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitutionWithWrittenDenominators, rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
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
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.add_mul_sin_pos_of_nonneg
      hc hsc ha₀ hq hF.1
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    rw [s₀]
    refine ⟨fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact le_of_lt (by assumption) | positivity, _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact le_of_lt (by assumption) | positivity, ?_⟩
      rw [mul_assoc (env "f"), t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      have t₅ := t₁.ne'
      have t₆ := t₂.ne'
      field_simp
      linear_combination T * t - (T * env "a" * A) * s₂⟩

/-- The sine coordinate only needs the balance and the written real radicands and divisors. -/
def rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitutionWithPositiveRadicands : CalculusRule := { rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitutionWithPositiveRadicands"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:55"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0),
      .ge (.var "a") (.int 0)] }

noncomputable def rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitutionWithPositiveRadicands.heads : List HeadSemantics := rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitution.heads

theorem rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitutionWithPositiveRadicands_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitutionWithPositiveRadicands.heads rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitutionWithPositiveRadicands .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitutionWithPositiveRadicands.heads, rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have haNonneg : 0 < env "a" ∨ env "a" = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using
        (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    refine ⟨hf₀, fun σ => env "a" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitutionWithPositiveRadicands, rubi04_01_02_01Rule055TwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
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
    have x₁ := sine_radicand_pos (haNonneg.resolve_right ha₀) hc hsc hq
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    rw [s₀, RealRule.rpow_sub_half_eq_div_sqrt x₁]
    refine ⟨fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) | positivity, _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | exact le_of_lt (by assumption) | positivity, ?_⟩
      rw [mul_assoc (env "f"), t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination (M * T) * t - (M * T * env "a" * A) * s₂⟩

end OSR.Rubi
