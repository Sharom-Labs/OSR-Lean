module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
public import OSR.Toolkit.EllipticRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
import OSR.Rubi.Chapter01.Section01_01_02_01.ProofsSubstitutions
import OSR.Toolkit.LocalFactor
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.NonintegerFractions
import OSR.Toolkit.RealRule
import OSR.Toolkit.SlitRoots
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open Calculus

/-- RUBI 1.1.2.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 19 (OSR legacy ID). -/
def rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution : CalculusRule := { rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01 with
  id := "integration.rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:19"
  priority := 100184
  description := "RUBI 1.1.2.1, source rule 19 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:19"
    "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m#18" "61e9c18ea248061cd83c67882f7c91a73cef912d",
  conditions := rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01.conditions ++
    [.ne (.var "a") (.int 0), .ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.1 #25: raising `4⁻¹` by 1. -/
theorem rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.conditions
      rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.body rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.result
      rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_one_quarter I, Toolkit.not_exists_toInt_five_quarters I, false_or] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (5 * 4⁻¹) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬P.pow (a + b * x ^ 2) (5 * 4⁻¹) = 0 ∨ P.powDefined
    (P.pow (a + b * x ^ 2) (5 * 4⁻¹)) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (1) (5 * 4⁻¹) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).const_mul _).fun_mul ((K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2) hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_inv hbb0)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (5 * 4⁻¹) = P.pow (a + b * t ^ 2) (4⁻¹) * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (5 * 4⁻¹) = W1 at *
  generalize P.pow (a + b * t ^ 2) (4⁻¹) = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_real : rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .real :=
  rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_01Rule019OneOverFourthRootOfQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution .real :=
  substitutionHoldsForAllExponents_of_sign_factor (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 1)
      rfl))
    have ha : env "a" < 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real] using (H₀ _
      (List.mem_of_getElem? (i := 0) rfl))
    refine ⟨2 * (√(env "b" / -env "a") / env "b"), fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℝ),
      fun v hF => ?_⟩
    dsimp only [rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution] at hF ⊢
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
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
      generalize √(env "b" / -env "a") = S at *
      generalize env "a" + env "b" * v ^ 2 = U at *
      generalize U ^ (4⁻¹ : ℝ) = y at *
      subst h4
      field_simp
      norm_num
      ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! ### `(a + b x²)^(-1/2)` -/

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (R : EllipticRadicandLaws I P) (A : InverseFunctionDerivativeLaws I)
    (hD : ∀ w, I.rootDefined (1 - w ^ 2) 2 → 1 - w ^ 2 ≠ 0 → I.fnDefined .arcsin w) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.conditions rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.body rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨da, a0⟩ := R.pos _ ha
  obtain ⟨db, b0⟩ := R.pos _ (R.neg_pos _ hb)
  have sa := R.sq _ da
  have sb := R.sq _ db
  have ra := R.root_ne_zero da a0
  have rb := R.root_ne_zero db b0
  have e : ∀ v, a + b * v ^ 2 = a * (1 - (I.root (-b) 2 * v * (I.root a 2)⁻¹) ^ 2) := fun v => by
    field_simp
    rw [sa, sb]
    ring
  simp only [e] at hF ⊢
  have h : ∀ᶠ v in 𝓝 t, 1 - (I.root (-b) 2 * v * (I.root a 2)⁻¹) ^ 2 ≠ 0 ∧
      I.fnDefined .arcsin (I.root (-b) 2 * v * (I.root a 2)⁻¹) :=
    hF.mono fun v hv => by
      obtain ⟨m1, m2⟩ := R.mul _ _ ha hv.1
      have n : 1 - (I.root (-b) 2 * v * (I.root a 2)⁻¹) ^ 2 ≠ 0 := fun h0 => hv.2 (by
        have := R.sq _ hv.1
        rw [h0, mul_zero] at this ⊢
        simpa using this)
      exact ⟨n, hD _ m1 n⟩
  refine ⟨h.mono fun v hv => by tauto, ?_⟩
  obtain ⟨n1, h1⟩ := h.self_of_nhds
  have hl : HasDerivAt (fun v => I.root (-b) 2 * v * (I.root a 2)⁻¹)
      (I.root (-b) 2 * (I.root a 2)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul (I.root (-b) 2)).mul_const (I.root a 2)⁻¹
  refine (((A.arcsin _ h1 n1).comp t hl).mul_const (I.root (-b) 2)⁻¹).congr_deriv ?_
  rw [(R.mul _ _ ha hF.self_of_nhds.1).2]
  field_simp

end

theorem rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (EllipticRadicandLaws.real HeadInterpretation.none) InverseFunctionDerivativeLaws.real fun w h _ => by
    have h1 : 0 ≤ 1 - w ^ 2 := h.2
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))

theorem rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm.Holds .complex :=
  rubi01_01_02_01Rule017OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (EllipticRadicandLaws.complex HeadInterpretation.none) InverseFunctionDerivativeLaws.complex fun _ h h0 => h.2.resolve_right h0

/-- From `rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01`, which holds with fewer conditions. -/
theorem rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution_holds_real : rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01) rfl [] (by simp [rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution, rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01]) (by simp)
    rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_real.off_all_cuts_real

/-- From `rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01`, which holds with fewer conditions. -/
theorem rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01) rfl [] (by simp [rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitution, rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01]) (by simp)
    rubi01_01_02_01Rule018OneOverSqrtQuadraticBinomialSubstitutionCopyFrom01_01_03_01_holds_off_all_cuts

/-! ### `(a + b x²)^(-1/4)` for `a < 0` -/

theorem rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <| by
  change SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none) (PowerExtension.complexWithHeads HeadInterpretation.none) "x"
    rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.conditions rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.body rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.result rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.integrals rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution.substs
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc => ?_
  have ha : ∃ r : ℝ, 0 < r ∧ env "a" = -r := by
    have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.complex] at h
    exact ⟨-(env "a").re, by simpa using h.2, Complex.ext (by simp) (by simpa using h.1)⟩
  have b0 : env "b" ≠ 0 := by
    have h := hc _ (List.mem_of_getElem? (i := 1) rfl)
    simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.complex] using h
  obtain ⟨r, hr, ha⟩ := ha
  refine ⟨fun v => 2 * ComplexFunctions.sqrt (env "b" / r * v ^ 2) * (env "b" * v)⁻¹,
    fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ), fun t hF => ?_⟩
  slope_values [rubi01_01_02_01Rule022OneOverFourthRootOfQuadraticBinomialSubstitution] at hF ⊢
  simp only [Section01_01_02_01.complex_power_defined_two, Section01_01_02_01.complex_power_defined_four, Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complex_neg_one_is_int_or_power_defined, Section01_01_02_01.complexWithHeads_pow_two, Section01_01_02_01.complexWithHeads_pow_four, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff,
    Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complex_power_defined_nonint_iff_mem_slitPlane _ Section01_01_02_01.one_quarter_ne_int] at hF ⊢
  have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : ∀ v, env "b" / r * v ^ 2 = 1 + (env "a" + env "b" * v ^ 2) / r := fun v => by
    rw [ha]; field_simp; ring
  have hS : ∀ᶠ v in 𝓝 t, env "b" / r * v ^ 2 ∈ Complex.slitPlane := hF.mono fun v hv => by
    rw [e1]; exact Section01_01_02_01.one_add_div_pos_mem_slitPlane hr hv.1.2.2
  constructor
  · obtain ⟨t0, h⟩ := Section01_01_02_01.eventually_sqrt_mul_sq_eq_mul_div hS.self_of_nhds
    filter_upwards [h, eventually_ne_nhds t0] with v hv v0
    rw [hv]
    field_simp
  · filter_upwards [hF, hS] with v hv hs
    have hq := hv.1.2.2
    have q0 := Complex.slitPlane_ne_zero hq
    have v0 : v ≠ 0 := by rintro rfl; simp at hs
    have s0 : ComplexFunctions.sqrt (env "b" / r * v ^ 2) ≠ 0 := fun h0 => by
      have := complex_sqrt_re hs
      simp [h0] at this
    have a0 : env "a" ≠ 0 := by rw [ha]; exact neg_ne_zero.2 r0
    have hY : (PowerExtension.complexWithHeads HeadInterpretation.none).pow (env "a" + env "b" * v ^ 2) (1 * 4⁻¹) =
        (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ) := by rw [one_mul]; rfl
    have h4 : ((env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 4 = env "a" + env "b" * v ^ 2 := by
      rw [← Complex.cpow_nat_mul]; norm_num
    have e2 : -1 * env "b" * v ^ 2 * (env "a")⁻¹ = env "b" / r * v ^ 2 := by
      rw [ha]; field_simp
    have e3 : 1 + -1 * ((env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 4 * (env "a")⁻¹ =
        env "b" / r * v ^ 2 := by
      rw [h4, e1, ha]; field_simp
    have hd : HasStrictDerivAt (fun v => (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ)) _ v :=
      (((hasStrictDerivAt_pow 2 v).const_mul (env "b")).const_add (env "a")).cpow_const hq
    rw [Complex.cpow_sub _ _ q0, Complex.cpow_one] at hd
    have Y0 : (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ) ≠ 0 := fun h0 => q0 (by
      rw [← h4, h0]; norm_num)
    rw [e3, hY]
    refine ⟨⟨hv.1, rfl⟩, fun E hE hx => ?_, ⟨trivial, ⟨⟨trivial, a0⟩, .inl hs⟩, s0⟩, _, hd, ?_, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), e2]
      exact ⟨⟨⟨⟨trivial, a0⟩, .inl hs⟩, mul_ne_zero b0 v0⟩, rfl⟩
    · simp [b0, v0, Y0, q0]
    · generalize (env "a" + env "b" * v ^ 2) ^ (4⁻¹ : ℂ) = Y at *
      generalize ComplexFunctions.sqrt (env "b" / r * v ^ 2) = S at *
      rw [← h4]
      push_cast
      field_simp
      norm_num

end OSR.Rubi
