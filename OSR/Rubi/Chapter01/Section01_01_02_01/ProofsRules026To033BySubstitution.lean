module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.NonintegerFractions
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.1 #36: raising `6⁻¹` by 1. -/
theorem rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction.conditions
      rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction.body rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction.result
      rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_one_sixth I, Toolkit.not_exists_toInt_seven_sixths I, false_or] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (7 * 6⁻¹) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) (7 * 6⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 2) (7 * 6⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (1) (7 * 6⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) 6⁻¹ = 0 ∨ P.powDefined
    (2 * P.pow (a + b * x ^ 2) (6⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbaw := al.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).const_mul _).fun_mul (((K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2) hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).const_mul _).fun_inv (by grind))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (7 * 6⁻¹) = P.pow (a + b * t ^ 2) (6⁻¹) * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (7 * 6⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 2) (6⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction_holds_real : rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction.HoldsForAllExponents .real :=
  rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_01Rule029OneOverSixthRootOfQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "v0" "v1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_02_01Rule033PowerOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "v0" "v1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution .real :=
  substitutionHoldsForAllExponents_of_sign_factor (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have ha : env "a" < 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _
      (List.mem_of_getElem? (i := 0) rfl))
    refine ⟨2 * (√(env "b" / -env "a") / env "b"), fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℝ),
      fun v hF => ?_⟩
    dsimp only [rubi01_01_02_01Rule026OneOverQuadraticBinomialToThreeFourthsSubstitution] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    have hF₀ := hF.self_of_nhds
    simp only [RealRule.rpow_quarter hF₀.1]
    obtain ⟨hU, h⟩ := hF₀
    have ha₀ := ha.ne
    have hv : v ≠ 0 := by
      rintro rfl
      norm_num at hU
      linarith
    have hb' : 0 < env "b" := by
      by_contra h
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h)) (sq_nonneg v)]
    have hs : 0 < env "b" / -env "a" := div_pos hb' (neg_pos.2 ha)
    have e : √(-1 * env "b" * v ^ 2 * (env "a")⁻¹) = √(env "b" / -env "a") * |v| := by
      rw [show -1 * env "b" * v ^ 2 * (env "a")⁻¹ = env "b" / -env "a" * v ^ 2 by field_simp,
        Real.sqrt_mul hs.le,
        Real.sqrt_sq_eq_abs]
    have e₁ : 1 + -1 * (env "a" + env "b" * v ^ 2) * (env "a")⁻¹ = -1 * env "b" * v ^ 2 * (env
      "a")⁻¹ := by
      field_simp
      ring
    have p : 0 ≤ -1 * env "b" * v ^ 2 * (env "a")⁻¹ := by
      rw [show -1 * env "b" * v ^ 2 * (env "a")⁻¹ = env "b" / -env "a" * v ^ 2 by field_simp]
      positivity
    have s := (Real.sqrt_pos.2 hs).ne'
    have hv' := abs_ne_zero.2 hv
    have hy := Real.rpow_pos_of_pos hU 4⁻¹
    have hd := RealRule.hasStrictDerivAt_rpow_quarter (((hasStrictDerivAt_pow 2 v).const_mul (env
      "b")).const_add
      (env "a")) hU
    rw [e₁, e]
    refine ⟨hv, hU, fun E hE hx => ?_, ⟨⟨ha.ne, p⟩, mul_ne_zero s hv'⟩, _, hd, ?_, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), e]
      exact ⟨⟨⟨ha.ne, p⟩, mul_ne_zero hb hv⟩, by ring⟩
    · simp [hb, hv, hy.ne', hU.ne']
    · have h4 := RealRule.rpow_quarter hU
      have h5 : (env "a" + env "b" * v ^ 2) ^ (3 * 4⁻¹ : ℝ) = ((env "a" + env "b" * v ^ 2) ^ (4⁻¹ :
        ℝ)) ^ 3 := by
        rw [show (3 * 4⁻¹ : ℝ) = 4⁻¹ * 3 by ring, Real.rpow_mul hU.le]
        norm_cast
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
      rw [h5]
      generalize √(env "b" / -env "a") = S at *
      generalize env "a" + env "b" * v ^ 2 = U at *
      generalize U ^ (4⁻¹ : ℝ) = y at *
      subst h4
      field_simp
      norm_num
      ring

end

end OSR.Rubi
