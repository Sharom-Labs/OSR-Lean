module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The real sine-coordinate substitution only needs its written slope divisor. -/
def rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution with
    id := "integration.rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:28"
    conditions := [.ne (.var "d") (.int 0)] }

noncomputable def rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope.heads : List HeadSemantics := []

theorem rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope.heads rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "c") (b := "d") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hd₀ : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 0)
      rfl))
    refine ⟨hd₀, fun σ => (env "d")⁻¹ * σ, fun v => Real.sin (env "c" + env "d" * v), fun v hc hF =>
      ?_⟩
    dsimp only [rubi04_01_01_01Rule035PowerOfLinearInSinSubstitutionWithNonzeroSlope, rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "c" + env "d" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "c") (env "d") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "c" + env "d" * v) * env "d" ≠ 0 := mul_ne_zero hc hd₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.one_add_sin_pos_and_one_sub_sin_pos hc hsc
    have r := RealRule.sqrt_mul_sqrt_eq_abs u₁ u₃
    have r₀ : √(1 + Real.sin (env "c" + env "d" * v)) * √(1 + -1 * Real.sin (env "c" + env "d" * v))
      ≠ 0 := r ▸ hc'.ne'
    rw [s₀, r]
    refine ⟨fun E hE hx => ?_, ⟨hF, by
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity⟩, _, hD, hf₁, ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "d" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "d"), r]
      generalize |Real.cos (env "c" + env "d" * v)| = A at *
      rw [s₁]
      field_simp
    · skip
      generalize (env "a" + env "b" * Real.sin (env "c" + env "d" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "c" + env "d" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -T * s₂⟩

end OSR.Rubi
