module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules006To068
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.FreeFactor
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigExcluded

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_07Rule046PowerOfBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_07Rule046PowerOfBinomialInSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_away_from_zeros_of_cofactor K (fun _ _ => rfl) (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _ h =>
      A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.undefinedAtZerosOf (.pow K (S.add_mul_sin_even_pow_up_to_power_quotient_reversed K rfl hq1 hq2 hS hn (by decide) (S.var (by decide)) (S.var (by
      decide))) hp (S.off "p" (by decide)))) (.add (.half K (.mul (S.hasIntegerValue_variable (m := "n") hn (by
      decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (jn * jp) (by ring)) (.lit 1)) (by ring))

theorem rubi04_01_07Rule046PowerOfBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule046PowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule046PowerOfBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule046PowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule046PowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule046PowerOfBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule046PowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule046PowerOfBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule046PowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule046PowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.x rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.conditions rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.body rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.result
      rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.integrals rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_cofactor_derivative 1 (.cos A) (by
          push_cast
          field_simp)
      (fun _ h => h) fun v hF => ?_⟩
    have hc0 : I.sin _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hq := (HasCofactorDerivative.cos A).sq (env "e" + env "f" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (S.add_mul_cofactor_fourth_eq_quartic K hq hC (S.var (by
      decide)) (S.var (by decide))) (S.var (by decide)) (by decide)))

theorem rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule049SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.x rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.conditions rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.body rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.result
      rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.integrals rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_cofactor_derivative 1 (.cos A) (by
          push_cast
          field_simp)
      (fun _ h => h) fun v hF => ?_⟩
    have hc0 : I.sin _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hq := (HasCofactorDerivative.cos A).sq (env "e" + env "f" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (S.cofactor_even_pow_eq_one_sub_sq_pow K hq hC hn (by decide)))) (S.var (by decide)) (by decide)))

theorem rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule050SinPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_away_from_zeros_of_cofactor K (fun _ _ => rfl) (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (evalWithPowers I P env (.fn "ff" (.args [.var "e",
      .var "f"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ =>
      ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.undefinedAtZerosOf (.mul hq1 (S.sin_even_pow_up_to_power_quotient K hq2 hS hm (by decide)) (.pow K (S.add_mul_sin_fourth_up_to_power_quotient K rfl hq1 hq2 hS
      (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide))))) (.add (.add (.half K
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.mul (.lit 2) (S.hasIntegerValue_variable (m := "p") hp
      (by decide)))) (.lit 1)) (by ring))

theorem rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule051SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_away_from_zeros_of_cofactor K (fun _ _ => rfl) (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (evalWithPowers I P env (.fn "ff" (.args [.var "e",
      .var "f"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun _ _ h h₁ =>
      ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.undefinedAtZerosOf (.mul hq1 (S.sin_even_pow_up_to_power_quotient K hq2 hS hm (by decide)) (.pow K (S.add_mul_sin_even_pow_up_to_power_quotient K rfl hq1 hq2 hS hn
      (by decide) (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide))))) (.add (.add
      (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.half K (.mul (S.hasIntegerValue_variable (m :=
      "n") hn (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by
      ring))

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule052SinPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.x rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.conditions rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.body rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.result
      rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.integrals rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 5) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_cofactor_derivative 1 (.sin A) (by field_simp) (fun _ h => h) fun v
      hF => ?_⟩
    have hc0 : I.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hq := (HasCofactorDerivative.sin A).sq (env "e" + env "f" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))

theorem rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule057CosPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.x rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.conditions rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.body rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.result
      rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.integrals rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.mul_power_left hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC hm) (.pow K (S.add_mul_sin_fourth_up_to_power_quotient K rfl hq1 hq2 hS (S.var (by
      decide)) (S.var (by decide))) hp (S.off "p" (by decide)))) (.add (.add (.half K (S.hasIntegerValue_variable (m
      := "m") hm (by decide)) (jm) (by ring)) (.mul (.lit 2) (S.hasIntegerValue_variable (m := "p") hp (by decide))))
      (.lit 1)) (by ring))

theorem rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule058CosPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.x rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.conditions rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.body rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.result
      rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.integrals rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.mul_power_left hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC hm) (.pow K (S.add_mul_sin_even_pow_up_to_power_quotient_reversed K rfl hq1 hq2 hS hn (by decide)
      (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide)))) (.add (.add (.half K
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.half K (.mul (S.hasIntegerValue_variable (m := "n") hn
      (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by ring))

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule059CosPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.x rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.conditions rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.body rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.result
      rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.integrals rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_cofactor_derivative (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var
      "f"])) ^ (2 * jm + 1)) (.sin A) (by field_simp) (fun _ h => h) fun v hF => ?_⟩
    have hc0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hR : evalWithPowers I P _ (.app1 .tan _) = _ := (A.tan_eq _).trans (congrArg (fun u => I.sin u *
      (I.cos u)⁻¹) hφ)
    have hq := (HasCofactorDerivative.sin A).sq (env "e" + env "f" * v)
    exact (S.ratio_odd_pow_mul_up_to_factor K hq hR hc0 hm (by decide) (.pow (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))

theorem rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.heads rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule065TanPowerTimesPowerOfBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.x rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.conditions rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.body rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.result
      rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.integrals rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, mul_one, one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq
      K rfl) (.mul hq1 (EqualValues.equalValuesUpToPowerQuotient (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by
      decide))) (.pow K (S.add_mul_sin_fourth_up_to_power_quotient_unexpanded K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp
      (S.off "p" (by decide)))) (.add (.mul (.lit 2) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (.lit 1))
      (by ring))

theorem rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule066TanPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.x rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.conditions rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.body rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.result
      rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.integrals rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.tan u, hδ,
      one_ne_zero, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ =>
      ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.tan u)
      (I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have fd : evalWithPowers I P (Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var
      "f"])))⁻¹ * I.tan u)) (.fn "ff" (.args [.var "e", .var "f"])) = N.monomial 1 0 0 0 := (s _ (.update
      _)).2.trans (by simp [MonomialBases.monomial, ha])
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (.of_equalValues (.pow (S.scaled hT (S.var (by decide))) (S.var (by
      decide)) (by decide))) (.pow (l := "p") K (.add_rev (.div_factor_right (.of_equalValues (S.var (by decide)))
      (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m := "n") hn (by
      decide)) (jn) (by ring)))) (.div_factor_right (.div_factor_right (.mul_power_right (m := "n") K vsin hn (.of_equalValues
      (S.var (by decide)))) (.pow K ⟨(s _ (.update _)).1, fd⟩ (S.hasIntegerValue_variable (m := "n") hn (by decide))))
      (.pow K (.var fx) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (by ring) (by ring) (by ring) (by
      ring)) hp (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩
      q1) (.add (.half K (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by
      decide))) (jn * jp) (by ring)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.heads rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.heads, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.heads rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected.heads, rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule068TanPowerTimesPowerOfBinomialInSinSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

/-! Substitutions with a free factor `ff[e, f]` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    substitutionHolds_undefinedAtZerosOf_of_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 2) rfl)
      (by simp [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [SubtermCanBeAbstracted]) (trig_substitution_holds_away_from_factor_zeros (a := "e") (b := "f") .cos (by decide) (by decide) (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hm : ∃ k : ℤ, env "m" * 2⁻¹ = k := by
        simpa [abstractFunctionVariables, evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
      have hp : ¬ ∃ k : ℤ, env "p" = k := RealRule.not_int_of_sub_half_int (by
        simpa [abstractFunctionVariables, evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
          (List.mem_of_getElem? (i := 1) rfl)))
      refine ⟨hf₀, fun _ => env "z" ^ (env "m" + 1) * (env "f")⁻¹, fun v => Real.sin (env "e" + env
        "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹ * (env "z")⁻¹, fun v hc hF => ?_⟩
      dsimp only [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have p₄ : ∀ u : ℝ, u ^ (4 : ℝ) = u ^ 4 := fun u => by exact_mod_cast Real.rpow_natCast u 4
      simp only [p₄] at hF ⊢
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := (RealRule.hasStrictDerivAt_tan_line hc).mul_const (env "z")⁻¹
      have hW : 0 < (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by positivity
      have hD₀ : (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ * env "f" * (env "z")⁻¹ ≠ 0 := mul_ne_zero
        (mul_ne_zero hW.ne' hf₀) (inv_ne_zero hz₀)
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 2 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 2 := fun q => by field_simp
      have z₃ : env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" *
        v))⁻¹ * (env "z")⁻¹) ^ 2 = (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f"
        * v))⁻¹) ^ 2 := by field_simp
      have z₄ : ∀ q : ℝ, q * env "z" ^ 4 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 4 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 4 := fun q => by field_simp
      have z₂ : 1 + (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹) ^ 2 =
        (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by
        field_simp
        linarith
      have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 4 :=
        RealRule.pos_of_not_int hp (by
        (try casesm* _ ∧ _)
        assumption)
      have x₂ := Real.rpow_pos_of_pos x₁ (env "p")
      have hW₂ : 0 < (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ 2 := by positivity
      have k₁ := Real.rpow_pos_of_pos hW (2 * env "p")
      have hm₁ := RealRule.exists_int_of_exists_half_int hm
      have hz := RealRule.rpow_ne_zero (.inl hm₁) hz₀
      have hz₁ : 0 < env "z" ∨ env "z" ≠ 0 ∧ ∃ k : ℤ, env "m" + 1 = k := .inr ⟨hz₀, hm₁.imp' (· + 1)
        fun k h => by
        rw [h]
        push_cast
        rfl⟩
      have k₂ := Real.rpow_pos_of_pos hW (env "m" * 2⁻¹)
      have hs : Real.sin (env "e" + env "f" * v) ≠ 0 := hF.1.elim (fun h => h.ne') fun h => h.1
      have hx : Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹ * (env
        "z")⁻¹ ≠ 0 := by positivity
      have hx' : 0 < Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹ * (env
        "z")⁻¹ ∨ Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹ * (env
        "z")⁻¹ ≠ 0 ∧ ∃ k : ℤ, env "m" = k := .inr ⟨hx, hm₁⟩
      rw [z₄, z₃, z₂, RealRule.sec_pow_four_add_tan_pow_four_eq hc]
      have x₃ := mul_pos x₁ hW₂
      refine ⟨⟨hc, hz₀⟩, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _, hD, hD₀,
                ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "a" (by decide) (by decide), hE "b" (by decide)
        (by decide), hE "p" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by
        decide) (by decide), hE "m" (by decide) (by decide), inv_pow, z₂, RealRule.sec_pow_four_add_tan_pow_four_eq hc]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        rw [Real.mul_rpow x₁.le hW₂.le, RealRule.sq_rpow hW.le]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 4) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (2 * env "p") = K at *
        field_simp
      · rw [Real.mul_rpow x₁.le hW₂.le, RealRule.sq_rpow hW.le, Real.rpow_add hW, Real.rpow_add hW,
        Real.rpow_one, RealRule.mul_inv_rpow_of_int hm₁, RealRule.mul_rpow_of_int_exponent hm₁, RealRule.inv_rpow_eq_inv_sq_rpow_half_of_even hm,
        Real.rpow_add_one hz₀]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 4) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (2 * env "p") = K at *
        generalize Real.sin (env "e" + env "f" * v) ^ env "m" = N at *
        generalize env "z" ^ env "m" = Z at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (env "m" * 2⁻¹) = L at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ = W at *
        field_simp)⟩

theorem rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    substitutionHoldsForAllExponents_of_abstracted_expression (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hp : ¬ ∃ k : ℤ, env "p" = k := RealRule.not_int_of_sub_half_int (by
        simpa [abstractFunctionVariables, evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
          (List.mem_of_getElem? (i := 0) rfl)))
      refine ⟨fun _ => env "z" * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) * (Real.cos
        (env "e" + env "f" * v))⁻¹ * (env "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have p₄ : ∀ u : ℝ, u ^ (4 : ℝ) = u ^ 4 := fun u => by exact_mod_cast Real.rpow_natCast u 4
      simp only [p₄] at hF ⊢
      have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := by
        (try casesm* _ ∧ _)
        assumption
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := (RealRule.hasStrictDerivAt_tan_line hc).mul_const (env "z")⁻¹
      have hW : 0 < (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by positivity
      have hD₀ : (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ * env "f" * (env "z")⁻¹ ≠ 0 := mul_ne_zero
        (mul_ne_zero hW.ne' hf₀) (inv_ne_zero hz₀)
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 2 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 2 := fun q => by field_simp
      have z₃ : env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" *
        v))⁻¹ * (env "z")⁻¹) ^ 2 = (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f"
        * v))⁻¹) ^ 2 := by field_simp
      have z₄ : ∀ q : ℝ, q * env "z" ^ 4 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 4 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 4 := fun q => by field_simp
      have z₂ : 1 + (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹) ^ 2 =
        (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by
        field_simp
        linarith
      have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 4 :=
        RealRule.pos_of_not_int hp (by
        (try casesm* _ ∧ _)
        assumption)
      have x₂ := Real.rpow_pos_of_pos x₁ (env "p")
      have hW₂ : 0 < (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ 2 := by positivity
      have k₁ := Real.rpow_pos_of_pos hW (2 * env "p")
      have z₅ : env "d" * env "z" * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f"
        * v))⁻¹ * (env "z")⁻¹) = env "d" * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹) := by field_simp
      rw [z₅, z₄, z₃, z₂, RealRule.sec_pow_four_add_tan_pow_four_eq hc]
      have x₃ := mul_pos x₁ hW₂
      refine ⟨hc, ⟨hc, hz₀⟩, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _, hD, hD₀,
                ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "a" (by decide) (by decide), hE "b" (by decide)
        (by decide), hE "p" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by
        decide) (by decide), inv_pow, z₂, RealRule.sec_pow_four_add_tan_pow_four_eq hc]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        rw [Real.mul_rpow x₁.le hW₂.le, RealRule.sq_rpow hW.le]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 4) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (2 * env "p") = K at *
        field_simp
      · rw [Real.mul_rpow x₁.le hW₂.le, RealRule.sq_rpow hW.le, Real.rpow_add hW, Real.rpow_one]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 4) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (2 * env "p") = K at *
        generalize (env "d" * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" *
          v))⁻¹)) ^ env "m" = L at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ = W at *
        field_simp)⟩

end

end OSR.Rubi
