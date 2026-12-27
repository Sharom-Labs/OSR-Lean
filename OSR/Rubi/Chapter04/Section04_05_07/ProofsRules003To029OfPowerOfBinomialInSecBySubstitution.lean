module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules003To029
public import OSR.Toolkit.SubstitutionRule
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (T : TrigStrictDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution.conditions rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution.body
      rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution.result rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution.integrals rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF =>
    ⟨I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
    substitutedValueAtWithPowers, K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
    env "p" = p at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨-, ⟨hd, hc⟩, -, -, hf, -⟩ := hcs
  obtain ⟨hs, hp⟩ := hF
  have ht : ∀ᶠ v in 𝓝 t, I.tanDefined (e + f * v) := hs.mono fun v => A.sec_defined_iff_tan.1
  have h1 : ∀ v, 1 + c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 = 1 + I.tan (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, I.tanDefined (e + f * v) →
      a + b + 2 * b * c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 +
        b * c ^ 4 * (I.tan (e + f * v) * c⁻¹) ^ 4 = a + b * I.fn .sec (e + f * v) ^ 4 := by
    intro v hv
    rw [show I.fn .sec (e + f * v) ^ 4 = (I.fn .sec (e + f * v) ^ 2) ^ 2 by ring,
      ← A.one_add_tan_sq hv]
    field_simp
    ring
  have h3 := A.one_add_tan_sq_ne_zero ht.self_of_nhds
  refine ⟨⟨ht, hd, .inl hc⟩, (T.hasStrictDerivAt_tan_linear A ht.self_of_nhds).mul_const _, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ?_⟩, hd, ?_⟩, ?_, hd, .inl hf⟩
  · filter_upwards [ht, hp] with v h4 h5
    rwa [h2 v h4]
  · filter_upwards [ht] with v h4
    rw [h1]
    exact .inl (A.one_add_tan_sq_ne_zero h4)
  · rw [h1, h2 t ht.self_of_nhds]
    field_simp

theorem rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution.heads rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution.heads], fun E _ => rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution.heads rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution.heads], fun E _ => rubi04_05_07Rule010PowerOfQuarticBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)⟩

end

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_05_07Rule003PowerOfSecSquaredSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule003PowerOfSecSquaredSubstitution.x rubi04_05_07Rule003PowerOfSecSquaredSubstitution.conditions rubi04_05_07Rule003PowerOfSecSquaredSubstitution.body rubi04_05_07Rule003PowerOfSecSquaredSubstitution.result
      rubi04_05_07Rule003PowerOfSecSquaredSubstitution.integrals rubi04_05_07Rule003PowerOfSecSquaredSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.var (m := "b") (by decide) (by decide)) s) (.inv K (.var (m := "f") (by decide) (by
      decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (env "b") (.tan A) (by
      field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact (S.mul_sec_sq_pow_eq_quadratic_pow K rfl hq2 hE (by decide) (by decide))

theorem rubi04_05_07Rule003PowerOfSecSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule003PowerOfSecSquaredSubstitution.heads rubi04_05_07Rule003PowerOfSecSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule003PowerOfSecSquaredSubstitution.heads], fun E _ =>
    rubi04_05_07Rule003PowerOfSecSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule003PowerOfSecSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule003PowerOfSecSquaredSubstitution.heads rubi04_05_07Rule003PowerOfSecSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule003PowerOfSecSquaredSubstitution.heads], fun E _ =>
    rubi04_05_07Rule003PowerOfSecSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.x rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.conditions rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.body rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.result
      rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.integrals rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (EqualValues.equalValuesUpToPowerQuotient (.pow (S.add_mul_sec_sq_eq_quadratic K rfl hq2 hE (S.var (by decide)) (S.var (by decide))) (S.var
      (by decide)) (by decide))) (by simp))

theorem rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.heads rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.heads rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule009PowerOfQuadraticBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule011PowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.x rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.body rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (EqualValues.equalValuesUpToPowerQuotient (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl
      hq1 hq2 hE hn (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)) (by ring))))
      (S.var (by decide)) (by decide))) (by simp))

theorem rubi04_05_07Rule011PowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule011PowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule011PowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule011PowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule011PowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule011PowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule011PowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.x rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.body rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (evalWithPowers I P env (.fn "ff" (.args
      [.var "e", .var "f"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun
      _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl) (.mul hq1
      (S.sin_even_pow_up_to_power_quotient K hq2 hS hm (by decide)) (EqualValues.equalValuesUpToPowerQuotient (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1 hq2 hE hn (.half K (S.hasIntegerValue_variable (m := "n") hn (by
      decide)) (jn) (by ring)) (by ring)))) (S.var (by decide)) (by decide)))) (.add (.half K
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1)) (by ring))

theorem rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule013SinPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.x rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.conditions rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.body rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.result
      rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.integrals rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.var (m := "b") (by decide) (by decide)) s) (.inv K (.var (m := "f") (by decide) (by
      decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (env "b") (.tan A) (by
      field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact (.mul_left (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))
      (S.mul_sec_sq_pow_eq_quadratic_pow K rfl hq2 hE (by decide) (by decide)))

theorem rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.heads rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.heads], fun E _ =>
    rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.heads rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution.heads], fun E _ =>
    rubi04_05_07Rule021TanPowerTimesPowerOfSecSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.x rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.body rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (EqualValues.equalValuesUpToPowerQuotient (.app2 _ (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))
      (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1 hq2 hE hn
      (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)) (by ring)))) (S.var (by decide))
      (by decide)))) (by simp))

theorem rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule022TanPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.x rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.body rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_pow_mul K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl) (.mul_power_left hq1
      (S.sec_even_pow_eq_zpow K hq2 hE hm) (EqualValues.equalValuesUpToPowerQuotient (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by
      decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1 hq2 hE hn (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn)
      (by ring)) (by ring)))) (S.var (by decide)) (by decide)))) (.add (.half K (S.hasIntegerValue_variable (m := "m")
      hm (by decide)) (jm) (by ring)) (.mul (.lit (-1)) (.lit 1))) (by ring))

theorem rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule027SecPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.x rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.body rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨trivial, hsin, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.cos u, hδ,
      one_ne_zero, hcos, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.cos u)
      (I.cos u) (by field_simp)
    have fs : I.cos u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 0 (-1) := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', ht])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.pow (l := "p") K (.add_rev
      (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn (by
      decide)))) (.mul_power_right (m := "n") K vsec hn (.of_equalValues (S.var (by decide)))) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jm) (by ring)))) (.pow K (.pow K (.scaled S fs) (.mul (S.hasIntegerValue_variable (m := "n") hn (by
      decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide)))) (.lit (-1)))) (by ring) (by ring) (by ring)
      (by ring)

theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.x rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.body rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by decide))
      (.pow_int (z := 2 * jm + 1) K s hδ (.var (m := "m") (by decide) (by decide)) hm)) (mul_ne_zero
      h0f (zpow_ne_zero _ hδ))))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), evalWithPowers I P env (.fn "ff"
      (.args [.var "e", .var "f"])), 1, (I.fn .sec) u, hδ, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero
      hcos), rfl, fun N ha hb hc' ht hφ => ⟨-2 * jm - 2, 0, ?_, ?_⟩⟩
    · rw [show N.a ^ (-2 * jm - 2 : ℤ) = (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^
      (2 * jm + 1 : ℤ))⁻¹ * evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^ (-1 : ℤ) from (by
          rw [ha, ← zpow_neg, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec)
      u) ((I.fn .sec) u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      (I.fn .sec) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 (-1) := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, A.sec_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by
      decide)) (by decide)))) (S.var (by decide)) (by decide)))) (.pow K (.add_square S K ⟨trivial,
      by simp only [evalWithPowers, Int.cast_neg, Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.pow K (.var fx) (.add
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring)
      (by ring)

theorem rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule015SinPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.x rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.body rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have h0n : env "n" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 8) rfl))
    have h0p : env "p" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 9) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int (-1)) (.inv K (.mul (.var (m := "f") (by decide) (by decide))
      (.pow_int (z := jn * jp + 2 * jm) K s hδ (.add (.add (.var (m := "m") (by decide) (by decide))
      (.mul (.var (m := "n") (by decide) (by decide)) (.var (m := "p") (by decide) (by decide))))
      (.mul (.int (-1)) (.int 1))) (by
          rw [hm, hn, hp]
          push_cast
          ring)))
      (mul_ne_zero h0f (zpow_ne_zero _ hδ))))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨trivial, hsin, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.cos u, hδ,
      one_ne_zero, hcos, rfl, fun N ha hb hc' ht hφ => ⟨-jn * jp - 2 * jm - 1, 0, ?_, ?_⟩⟩
    · rw [show N.a ^ (-jn * jp - 2 * jm - 1 : ℤ) = (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var
      "f"])) ^ (jn * jp + 2 * jm : ℤ))⁻¹ * evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^
      (-1 : ℤ) from (by
          rw [ha, ← zpow_neg, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.cos u)
      (I.cos u) (by field_simp)
    have fs : I.cos u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.cos u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 (-1) := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht])
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 0 (-1) := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', ht])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vtan hm (.pow (l := "p") K (.add_rev
      (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn (by
      decide)))) (.mul_power_right (m := "n") K vsec hn (.of_equalValues (S.var (by decide)))) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jm) (by ring)))) (.pow K (.pow K (.var fx) (.add (S.hasIntegerValue_variable (m := "m") hm (by decide))
      (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))))) (.lit
      (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.x rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.body rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 5) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), evalWithPowers I P env (.fn "ff"
      (.args [.var "e", .var "f"])), 1, (I.fn .sec) u, hδ, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero
      hcos), rfl, fun N ha hb hc' ht hφ => ⟨-1, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec)
      u) ((I.fn .sec) u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      (I.fn .sec) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.tan hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vtan hm (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by
      decide)) (by decide)))) (S.var (by decide)) (by decide)))) (.pow K (.add_square S K ⟨trivial,
      by simp only [evalWithPowers, Int.cast_neg, Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.var fx) (.lit (-1)))) (by
      ring) (by ring) (by ring) (by ring)

theorem rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule020TanPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.x rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.body rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨trivial, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, 1, hδ,
      one_ne_zero, one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsec hm (.pow (l := "p") K (.add_rev (.div_factor_right
      (.of_equalValues (S.var (by decide))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K
      (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.mul_power_right (m := "n") K vsec hn
      (.of_equalValues (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring)) hp (S.off "p" (by
      decide)))) (.pow K (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (.add
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m
      := "p") hp (by decide)))) (.lit 1)) (jn * jp + jm + 1) (by ring))) (.lit (-1)))) (by ring) (by
      ring) (by ring) (by ring)

theorem rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule028SecPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.x rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.conditions rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.body rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.result
      rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.integrals rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨trivial, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, 1, hδ,
      one_ne_zero, one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsec hm (.of_equalValues (.pow (MonomialQuotientValue.equalValues (.add
      (.of_equalValues (S.var (by decide))) (.div_factor_right (.mul_power_right (m := "n") K vsec hn (.of_equalValues (S.var
      (by decide)))) (.pow K (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable
      (m := "n") hn (by decide)) (jn) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by
      ring)) (by ring) (by ring) (by ring) (by ring)) (S.var (by decide)) (by decide)))) (.pow K
      (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (.lit 1)) (jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by
      ring)

theorem rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.heads rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_07Rule029SecPowerTimesPowerOfBinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

end OSR.Rubi
