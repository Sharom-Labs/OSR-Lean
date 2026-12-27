module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_real_integer_exponents : rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.Holds .real := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  have ht : Real.tan (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.real] at h
    tauto
  have hn : Real.sin (env "e" + env "f" * env "x") ≠ 0 := by
    contrapose! ht
    simp [Real.tan_eq_sin_div_cos, ht]
  have hc : Real.cos (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.real] at h
    tauto
  have ex : ((Real.tan (env "e" + env "f" * env "x"))^2)⁻¹ = (1 + -(Real.sin (env "e" + env "f" * env "x"))^2) * ((Real.sin (env "e" + env "f" * env "x"))^2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc,hn]
    linear_combination circle
  norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.real, hn, ht, hc] at h ⊢
  exact ⟨h, by rw [mul_assoc, ← ex]⟩

theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_complex_integer_exponents : rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.Holds .complex := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have circle := Complex.sin_sq_add_cos_sq (env "e" + env "f" * env "x")
  have ht : Complex.tan (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.complex] at h
    tauto
  have hn : Complex.sin (env "e" + env "f" * env "x") ≠ 0 := by
    contrapose! ht
    simp [Complex.tan_eq_sin_div_cos, ht]
  have hc : Complex.cos (env "e" + env "f" * env "x") ≠ 0 := by
    norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.complex] at h
    tauto
  have ex : ((Complex.tan (env "e" + env "f" * env "x"))^2)⁻¹ = (1 + -(Complex.sin (env "e" + env "f" * env "x"))^2) * ((Complex.sin (env "e" + env "f" * env "x"))^2)⁻¹ := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hc,hn]
    linear_combination circle
  norm_num [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, Defined, eval, FieldInterpretation.complex, hn, ht, hc] at h ⊢
  exact ⟨h, by rw [mul_assoc, ← ex]⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.1.3 #17: rewriting as the same integral. -/
theorem rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.conditions
      rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.body rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.result
      rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_real : rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_complex : rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule017TanPowerTimesPowerOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.3 #18: rewriting as another integral. -/
theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.conditions rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.body
      rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.result rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hE1 : ∀ᶠ x in 𝓝 t, ¬I.sin (e + f * x) ^ 2 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 2) (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hb10 hb30 tri hc0 hs0
  grind

theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_real : rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_complex : rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule018PowerOfLinearInSinOverTanSquaredRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.x rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.conditions rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.body rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.result
      rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.integrals rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "p" (by decide) hF)
    refine ⟨trivial, hcos, 1, env "b", I.sin u, one_ne_zero, h0b, hsin, rfl, fun N ha hb hc' ht hφ
      => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have fx : Function.update env "x" (env "b" * I.sin u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 - (env "b" * I.sin u) ^ 2 = N.monomial 0 2 2 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "p") K vtan hp (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.expression_to_variable (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K (.var fx)
      (S.hasIntegerValue_variable (m := "p") hp (by decide)))) (.pow K (.pow K (.sub_square_var K hy (S.square (m :=
      "b") K (by decide)) q1) (.half K (.add (S.hasIntegerValue_variable (m := "p") hp (by decide)) (.lit 1)) (jp) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution .real :=
  rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule016TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hb₀ : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hp : ∃ k : ℤ, env "p" * 2⁻¹ = k := by
      simpa [evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
        (List.mem_of_getElem? (i := 2) rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_exists_int_of_nint_condition (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "a" * σ * (env "b" * env "f")⁻¹, fun v => env "b" * Real.sin (env "e" + env
      "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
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
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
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
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD.const_mul (env "b"), mul_ne_zero hb₀ hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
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

end

end OSR.Rubi
