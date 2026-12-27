module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules048To064OfPowerOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules083To095WithPowersOfCosAndLinearInSin
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section
noncomputable section

/-! # Sine substitutions for a scaled cosine power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

private theorem conjugate_power_chart {a U V c p m : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (h : U * V = (a * c) ^ 2) (hU : 0 < U ↔ 0 < a) (hV : 0 < V ↔ 0 < a)
    (hm : 0 < U ∨ U ≠ 0 ∧ ∃ k : ℤ, m = k)
    (hq : 0 < a ∨ ∃ k : ℤ, (p + -1) * 2⁻¹ = k) :
    let q := (p + -1) * 2⁻¹
    let dom (x t : ℝ) := 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, t = j
    dom U q ∧ dom V q ∧ dom U (m + q) ∧ dom a p ∧
      a ^ p ≠ 0 ∧ U ^ q ≠ 0 ∧ V ^ q ≠ 0 ∧
      U ^ q * V ^ q = a ^ p * a⁻¹ * (|c| ^ p * |c|⁻¹) ∧ U ^ (m + q) = U ^ m * U ^ q := by
  dsimp only
  let q := (p + -1) * 2⁻¹
  have hUV := mul_ne_zero ha hc
  have hUn : U ≠ 0 := (mul_ne_zero_iff.mp (h ▸ pow_ne_zero 2 hUV)).1
  have hVn : V ≠ 0 := (mul_ne_zero_iff.mp (h ▸ pow_ne_zero 2 hUV)).2
  have hcabs : |c| ≠ 0 := abs_ne_zero.mpr hc
  have he : (2 : ℝ) * q = p - 1 := by dsimp [q]; ring
  have hprod : (U * V) ^ q = a ^ p * a⁻¹ * (|c| ^ p * |c|⁻¹) := by
    rw [h, mul_pow, ← sq_abs c, Real.mul_rpow (sq_nonneg a) (sq_nonneg |c|),
      ← Real.rpow_two |c|, ← Real.rpow_mul (abs_nonneg c), he, Real.rpow_sub_one hcabs, div_eq_mul_inv]
    have hpow : (a ^ (2 : ℕ)) ^ q = a ^ (p - 1) := by
      rcases hq with hp | ⟨j, hj⟩
      · rw [← Real.rpow_two a, ← Real.rpow_mul hp.le, he]
      · change q = (j : ℝ) at hj
        rw [← he, hj, show (2 : ℝ) * j = ((2 * j : ℤ) : ℝ) by push_cast; ring,
          Real.rpow_intCast, Real.rpow_intCast, ← zpow_natCast, zpow_mul, zpow_natCast]
        congr 1
    rw [hpow, Real.rpow_sub_one ha, div_eq_mul_inv]
  rcases hq with hp | ⟨j, hj⟩
  · have hu := hU.2 hp
    have hv := hV.2 hp
    exact ⟨.inl hu, .inl hv, .inl hu, .inl hp, (Real.rpow_pos_of_pos hp _).ne',
      (Real.rpow_pos_of_pos hu _).ne', (Real.rpow_pos_of_pos hv _).ne',
      (Real.mul_rpow hu.le hv.le).symm.trans hprod, Real.rpow_add hu _ _⟩
  · change q = (j : ℝ) at hj
    have hp : ∃ k : ℤ, p = k := ⟨2 * j + 1, by push_cast; rw [hj] at he; linarith⟩
    have hs : (0 < U ∨ U ≠ 0 ∧ ∃ k : ℤ, m + q = k) ∧ U ^ (m + q) = U ^ m * U ^ q := by
      rcases hm with hu | ⟨_, k, hk⟩
      · exact ⟨.inl hu, Real.rpow_add hu _ _⟩
      · exact ⟨.inr ⟨hUn, k + j, by push_cast; rw [hk, hj]⟩,
          by rw [hk, hj, ← Int.cast_add, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ hUn]⟩
    exact ⟨.inr ⟨hUn, j, hj⟩, .inr ⟨hVn, j, hj⟩, hs.1, .inr ⟨ha, hp⟩,
      RealRule.rpow_ne_zero (.inl hp) ha, RealRule.rpow_ne_zero (.inl ⟨j, hj⟩) hUn,
      RealRule.rpow_ne_zero (.inl ⟨j, hj⟩) hVn,
      (RealRule.mul_rpow_of_int_exponent ⟨j, hj⟩).symm.trans hprod, hs.2⟩

/-- The scaled cosine substitution on the domain of its conjugate powers. -/
def rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains : CalculusRule := { rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:53"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0)] }

theorem rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    refine ⟨fun σ => env "a" ^ env "m" * env "g" * (env "g" * σ) ^ (env "p" + -1) * (env "f")⁻¹, fun
      v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains, rubi04_01_02_02Rule053CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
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
    have hg₀ := left_ne_zero_of_mul (hF.1.1.elim ne_of_gt And.left)
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul (hF.1.1.elim (fun h =>
      h.ne') fun h => h.1)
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
    have t := RealRule.sqrt_mul_sqrt_eq_abs w₁ w₃
    have t₃ := Real.mul_self_sqrt w₁.le
    obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := RealRule.rpow_mul_of_eq_sign_mul_abs hg₀ hc s₁ s₃ hF.1.1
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
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by
      decide), hE "g" (by decide) (by decide), hE "m" (by decide) (by decide), hE "p" (by decide)
      (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | positivity, ?_⟩
      rw [q₂, q₄, mul_assoc (env "f"), RealRule.rpow_half_sub_one u₁ u₂ hc u₃]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      field_simp
    · rw [q₀, q₄, eX, hmul, mul_assoc ((env "d" * Real.sin (env "e" + env "f" * v)) ^
      env "n"), RealRule.rpow_add_half_mul_rpow_half_eq_abs w₁ w₂ hc w₃]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "m" = N at *
      generalize (1 + env "b" * (env "a")⁻¹ * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp

/-- The scaled cosine substitution on the domain of its conjugate powers. -/
def rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains : CalculusRule := { rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:54"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0),
      .or (.gt (.var "a") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))] }

theorem rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have horder : 0 < env "a" ∨ ∃ j : ℤ, (env "p" + -1) * 2⁻¹ = j := by
      have h := H₀ _ (List.mem_of_getElem? (i := 2) rfl)
      rcases h with ha | hp
      · exact .inl (by simpa [evalWithPowers, FieldInterpretation.real] using ha.2.2)
      · right
        simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using
          RealRule.exists_int_eval_eq_of_condition hp
    refine ⟨fun σ => env "g" * (env "g" * σ) ^ (env "p" + -1) * (env "f" * (env "a" ^ env "p" * (env
      "a")⁻¹))⁻¹, fun v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionWithRealConjugateDomains, rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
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
    have hg₀ := left_ne_zero_of_mul (hF.1.1.elim ne_of_gt And.left)
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul (hF.1.1.elim (fun h =>
      h.ne') fun h => h.1)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    let z := env "e" + env "f" * v
    let U := env "a" + env "b" * Real.sin z
    let V := env "a" + -1 * env "b" * Real.sin z
    have hUV : U * V = (env "a" * Real.cos z) ^ 2 := by
      dsimp [U, V, z]
      linear_combination -(env "a" ^ 2) * hsc + Real.sin z ^ 2 * hq
    obtain ⟨w₁, w₂, _⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc ha₀ hq
    have hU : U = env "a" * (1 + env "b" * (env "a")⁻¹ * Real.sin z) := by
      dsimp [U, z]
      field_simp
    have hV : V = env "a" * (1 + -1 * env "b" * (env "a")⁻¹ * Real.sin z) := by
      dsimp [V, z]
      field_simp
    obtain ⟨dU, dV, dM, dA, p₂, nU, nV, p₁, p₃⟩ := conjugate_power_chart ha₀ hc hUV
      (hU ▸ mul_pos_iff_of_pos_right w₁) (hV ▸ mul_pos_iff_of_pos_right w₂) hF.2 horder
    dsimp only [U, V, z] at dU dV dM dA p₂ nU nV p₁ p₃
    obtain ⟨q₀, _, q₂, _, q₄, q₅, q₆, q₇, q₈⟩ := RealRule.rpow_mul_of_eq_sign_mul_abs hg₀ hc s₁ s₃ hF.1.1
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          assumption, _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide), hE "p" (by decide)
      (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | positivity, ?_⟩
      rw [q₂, q₄, mul_assoc (env "f"), p₁]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      field_simp
    · rw [q₀, q₄, mul_assoc ((env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n"),
      p₃, mul_assoc ((env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m"), p₁]
      generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp

/-- The scaled cosine substitution on the domain of its conjugate powers. -/
def rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealConjugateDomains : CalculusRule := { rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitution with
    id := "integration.rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealConjugateDomains"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:88"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0),
      .or (.gt (.var "a") (.int 0)) (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))] }

theorem rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealConjugateDomains_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealConjugateDomains .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have horder : 0 < env "a" ∨ ∃ j : ℤ, (env "p" + -1) * 2⁻¹ = j := by
      have h := H₀ _ (List.mem_of_getElem? (i := 2) rfl)
      rcases h with ha | hp
      · exact .inl (by simpa [evalWithPowers, FieldInterpretation.real] using ha.2.2)
      · right
        simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using
          RealRule.exists_int_eval_eq_of_condition hp
    refine ⟨fun σ => env "g" * (env "g" * σ) ^ (env "p" + -1) * (env "f" * (env "a" ^ env "p" * (env
      "a")⁻¹))⁻¹, fun v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitutionWithRealConjugateDomains, rubi04_01_02_02Rule091CosPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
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
    have hg₀ := left_ne_zero_of_mul (hF.1.1.elim ne_of_gt And.left)
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul (hF.1.1.elim (fun h =>
      h.ne') fun h => h.1)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    let z := env "e" + env "f" * v
    let U := env "a" + env "b" * Real.sin z
    let V := env "a" + -1 * env "b" * Real.sin z
    have hUV : U * V = (env "a" * Real.cos z) ^ 2 := by
      dsimp [U, V, z]
      linear_combination -(env "a" ^ 2) * hsc + Real.sin z ^ 2 * hq
    obtain ⟨w₁, w₂, _⟩ := RealRule.one_add_ratio_mul_sin_pos_and_conjugate hc hsc ha₀ hq
    have hU : U = env "a" * (1 + env "b" * (env "a")⁻¹ * Real.sin z) := by
      dsimp [U, z]
      field_simp
    have hV : V = env "a" * (1 + -1 * env "b" * (env "a")⁻¹ * Real.sin z) := by
      dsimp [V, z]
      field_simp
    obtain ⟨dU, dV, dM, dA, p₂, nU, nV, p₁, p₃⟩ := conjugate_power_chart ha₀ hc hUV
      (hU ▸ mul_pos_iff_of_pos_right w₁) (hV ▸ mul_pos_iff_of_pos_right w₂) hF.1.2 horder
    dsimp only [U, V, z] at dU dV dM dA p₂ nU nV p₁ p₃
    obtain ⟨q₀, _, q₂, _, q₄, q₅, q₆, q₇, q₈⟩ := RealRule.rpow_mul_of_eq_sign_mul_abs hg₀ hc s₁ s₃ hF.1.1
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          assumption, _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide), hE "p" (by decide)
      (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | positivity, ?_⟩
      rw [q₂, q₄, mul_assoc (env "f"), p₁]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      field_simp
    · rw [q₀, q₄, p₃, mul_assoc ((env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m"), p₁]
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp

end OSR.Rubi
