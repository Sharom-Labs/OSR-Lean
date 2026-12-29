module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules015To099
import OSR.Toolkit.HeadFree
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions with one more condition over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- Only the affine balance, scale and order identities enter the substitution. -/
def rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAtDefinedRealScale : CalculusRule :=
  { rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionNondegenerate with
    id := "integration.rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAtDefinedRealScale"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:89"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
      .ne (.var "u1") (.int 0), .ne (.var "v1") (.int 0),
      .or (.int (.var "m")) (.gt (.app2 .mul (.var "u1") (.pow (.var "v1") (.int (-1)))) (.int 0))] }

noncomputable def rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAtDefinedRealScale.heads : List HeadSemantics :=
  rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionNondegenerate.heads

theorem rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAtDefinedRealScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAtDefinedRealScale.heads rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAtDefinedRealScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAtDefinedRealScale.heads,
    rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionNondegenerate.heads, rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution.heads], fun E _ => substitutionHoldsForAllExponents_withHeadInterpretation E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env H₀ => by
      have hn : env "n2" = 2 * env "n" := by
        simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
      have hu1 : env "u1" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "u1") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hv1 : env "v1" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "v1") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hq : env "u0" * env "v1" = env "u1" * env "v0" := by
        simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
      have h₀ : ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env (.or (.int (.var "m")) (.gt (.app2 .mul (.var
        "u1") (.pow (.var "v1") (.int (-1)))) (.int 0))) := (H₀ _ (List.mem_of_getElem? (i := 4)
        rfl))
      have hr : (∃ k : ℤ, env "m" = k) ∨ 0 < env "u1" * (env "v1")⁻¹ :=
        h₀.imp (fun h => RealRule.exists_int_eval_eq_of_condition (e := .var "m") h) fun h => by
          simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one, hv1] using h
      refine ⟨(env "u1" * (env "v1")⁻¹) ^ env "m" * (env "v1")⁻¹, fun v => env "v0" + env "v1" * v,
        fun v hF => ?_⟩
      dsimp only [rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAtDefinedRealScale, rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionNondegenerate] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
        RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
        RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
        RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have eu : env "u0" + env "u1" * v = env "u1" * (env "v1")⁻¹ * (env "v0" + env "v1" * v) := by
        field_simp
        linear_combination hq
      have hR : env "u1" * (env "v1")⁻¹ ≠ 0 := mul_ne_zero hu1 (inv_ne_zero hv1)
      have hD : HasStrictDerivAt (fun w => env "v0" + env "v1" * w) (env "v1") v := by
        simpa using ((hasStrictDerivAt_id v).const_mul (env "v1")).const_add (env "v0")
      rw [eu] at hF
      have k₁ : 0 < env "u1" * (env "v1")⁻¹ * (env "v0" + env "v1" * v) ∨ env "u1" * (env "v1")⁻¹ *
        (env "v0" + env "v1" * v) ≠ 0 ∧ ∃ k : ℤ, env "m" = k := by
        casesm* _ ∧ _
        assumption
      have k₂ : 0 < env "v0" + env "v1" * v ∨ env "v0" + env "v1" * v ≠ 0 ∧ ∃ k : ℤ, env "m" = k :=
        hr.elim (fun h => .inr ⟨right_ne_zero_of_mul (k₁.elim (fun h => h.ne') fun h => h.1), h⟩)
          fun h => k₁.imp (mul_pos_iff_of_pos_left h).1 fun h' => ⟨right_ne_zero_of_mul h'.1, h'.2⟩
      have k₃ := (RealRule.mul_rpow (RealRule.pos_or_ne_zero_and_int hr hR) k₂).2
      have k₄ := RealRule.rpow_ne_zero hr hR
      have k₅ : (env "v0" + env "v1" * v) ^ env "m" ≠ 0 := by
        rcases k₂ with h | ⟨h, h'⟩
        · exact (Real.rpow_pos_of_pos h _).ne'
        · exact RealRule.rpow_ne_zero (.inl h') h
      simp only [hn] at hF ⊢
      refine ⟨fun E hE hx => ?_, by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;> assumption, _, hD, hv1, ?_⟩
      · rw [hx, hE "u0" (by decide) (by decide), hE "u1" (by decide) (by decide), hE "v0" (by decide)
        (by decide), hE "v1" (by decide) (by decide), hE "m" (by decide) (by decide), eu]
        refine ⟨by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;> first | assumption | exact mul_ne_zero hv1 k₅, ?_⟩
        rw [k₃]
        generalize (env "v0" + env "v1" * v) ^ env "m" = V at *
        field_simp
      · rw [eu, k₃]
        linear_combination -((env "u1" * (env "v1")⁻¹) ^ env "m" * (env "v0" + env "v1" * v) ^ env "m"
          * (env "d" + env "e" * (env "v0" + env "v1" * v) ^ env "n") ^ env "q" * (env "a" + env "c" *
          (env "v0" + env "v1" * v) ^ (2 * env "n")) ^ env "p") * inv_mul_cancel₀ hv1)⟩

end

end OSR.Rubi
