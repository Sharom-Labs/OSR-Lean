module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules006To068
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.FreeFactor
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TanCarry
import OSR.Toolkit.TrigExcluded

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_away_from_zeros_of_cofactor K (fun _ _ => rfl) (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _ h =>
      A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .cos) (fun _ _ => rfl) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_inv K hq1 (S.add_mul_sin_sq_up_to_power_quotient K rfl hq1 hq2
      hS (S.var (by decide)) (S.var (by decide)))).undefinedAtZerosOf

theorem rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule013OneOverQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.x rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.conditions rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.body rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.result
      rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.integrals rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.substs :=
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
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (S.add_mul_cofactor_sq_eq_quadratic K hq hC (S.var (by decide))
      (S.var (by decide))) (S.var (by decide)) (by decide)))

theorem rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule018SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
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
      (.undefinedAtZerosOf (.mul hq1 (S.sin_even_pow_up_to_power_quotient K hq2 hS hm (by decide)) (.pow K (S.add_mul_sin_sq_up_to_power_quotient K rfl hq1 hq2 hS
      (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by decide))))) (.add (.add (.half K
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (S.hasIntegerValue_variable (m := "p") hp (by decide)))
      (.lit 1)) (by ring))

theorem rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule019SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.x rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.conditions rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.body rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.result
      rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.integrals rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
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
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (S.var (by decide))
      (S.mul_trig_pow_eq_scaled_variable_pow K hT (S.var (by decide)) 2)) (S.var (by decide)) (by decide)))

theorem rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule022CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.x rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.conditions rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.body rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.result
      rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.integrals rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.substs :=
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
      (.mul_power_left hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC hm) (.pow K (S.add_mul_sin_sq_up_to_power_quotient K rfl hq1 hq2 hS (S.var (by
      decide)) (S.var (by decide))) hp (S.off "p" (by decide)))) (.add (.add (.half K (S.hasIntegerValue_variable (m
      := "m") hm (by decide)) (jm) (by ring)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (.lit 1)) (by
      ring))

theorem rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule023CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.x rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.conditions rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.body rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.result
      rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.integrals rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.substs :=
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
      decide))) (.pow K (S.add_mul_sin_sq_up_to_power_quotient K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp
      (S.off "p" (by decide)))) (.add (S.hasIntegerValue_variable (m := "p") hp (by decide)) (.lit 1)) (by ring))

theorem rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule027TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.x rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.conditions rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.body rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.result
      rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.integrals rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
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
    exact (.mul_right (.mul_right_swapped (S.odd K hq hC hm (by decide)) (.pow (S.scaled hT (S.var (by
      decide))) (S.var (by decide)) (by decide))) (.pow (.app2 _ (S.var (by decide)) (S.mul_trig_pow_eq_scaled_variable_pow K
      hT (S.var (by decide)) 2)) (S.var (by decide)) (by decide)))

theorem rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule030CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.x rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.conditions rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.body rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.result
      rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.integrals rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hn) (.inv K (.var (m := "f") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (evalWithPowers I P env (.fn "ff" (.args
      [.var "e", .var "f"])) ^ (2 * jn : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun
      _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.mul hq1 (.mul_power_left hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC hm) (S.sin_even_pow_up_to_power_quotient K hq2 hS hn (by decide))) (.pow K
      (S.add_mul_sin_sq_up_to_power_quotient K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp (S.off "p" (by
      decide)))) (.add (.add (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (S.hasIntegerValue_variable (m :=
      "n") hn (by decide))) ((jm + jn)) (by ring)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (.lit 1))
      (by ring))

theorem rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule032CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.x rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.conditions rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.body rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.result
      rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.integrals rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.substs :=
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
    exact (S.ratio_odd_pow_mul_up_to_factor K hq hR hc0 hm (by decide) (.pow (.app2 _ (S.var (by decide)) (.pow
      (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by decide))) (S.var (by decide)) (by
      decide)))

theorem rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.heads rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.heads], fun E _ =>
    rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.heads rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution.heads], fun E _ =>
    rubi04_01_07Rule038TanPowerTimesSinPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_away_from_zeros_of_cofactor K (fun _ _ => rfl) (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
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
      (.undefinedAtZerosOf (.pow K (S.add_mul_sin_fourth_up_to_power_quotient K rfl hq1 hq2 hS (S.var (by decide)) (S.var (by decide))) hp
      (S.off "p" (by decide)))) (.add (.mul (.lit 2) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (.lit 1))
      (by ring))

theorem rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_07Rule042PowerOfQuarticBinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

/-! Substitutions with a free factor `ff[e, f]` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    substitutionHolds_undefinedAtZerosOf_of_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [SubtermCanBeAbstracted]) (trig_substitution_holds_away_from_factor_zeros (a := "e") (b := "f") .cos (by decide) (by decide) (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hp : ¬ ∃ k : ℤ, env "p" = k := RealRule.not_exists_int_of_nint_condition (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
      refine ⟨hf₀, fun _ => env "z" * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) *
        (Real.cos (env "e" + env "f" * v))⁻¹ * (env "z")⁻¹, fun v hc hF => ?_⟩
      dsimp only [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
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
      have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2 :=
        RealRule.pos_of_not_int hp (by
        (try casesm* _ ∧ _)
        assumption)
      have x₂ := Real.rpow_pos_of_pos x₁ (env "p")
      have k₁ := Real.rpow_pos_of_pos hW (env "p")
      rw [z₁, z₁, z₃, z₂, RealRule.add_mul_tan_sq_eq hc hsc, RealRule.add_mul_tan_sq_eq hc hsc]
      have x₃ := mul_pos x₁ hW
      refine ⟨⟨hc, hz₀⟩, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _, hD, hD₀,
                ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "a" (by decide) (by decide), hE "b" (by decide)
        (by decide), hE "p" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by
        decide) (by decide), inv_pow, RealRule.add_mul_tan_sq_eq hc hsc]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        rw [Real.mul_rpow x₁.le hW.le]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ env "p" = K at *
        field_simp
      · rw [Real.mul_rpow x₁.le hW.le, Real.rpow_add hW, Real.rpow_two]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ env "p" = K at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ = W at *
        field_simp)⟩

theorem rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    substitutionHolds_undefinedAtZerosOf_of_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [SubtermCanBeAbstracted]) (trig_substitution_holds_away_from_factor_zeros (a := "e") (b := "f") .cos (by decide) (by decide) (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 4)
        rfl))
      refine ⟨hf₀, fun σ => env "z" * σ * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) *
        (env "z")⁻¹, fun v hc hF => ?_⟩
      dsimp only [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      refine ⟨hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        exact s₂.symm
      · rw [Real.sqrt_sq (abs_nonneg _)]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination T * s₂ | linear_combination -T * s₂)⟩

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    substitutionHolds_undefinedAtZerosOf_of_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 2) rfl)
      (by simp [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [SubtermCanBeAbstracted]) (trig_substitution_holds_away_from_factor_zeros (a := "e") (b := "f") .cos (by decide) (by decide) (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hm : ∃ k : ℤ, env "m" * 2⁻¹ = k := by
        simpa [abstractFunctionVariables, evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
      refine ⟨hf₀, fun σ => env "z" ^ (env "m" + 1) * σ * (env "f")⁻¹, fun v => Real.sin (env "e" +
        env "f" * v) * (env "z")⁻¹, fun v hc hF => ?_⟩
      dsimp only [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      have hm₁ := RealRule.exists_int_of_exists_half_int hm
      have k₀ := (Real.rpow_pos_of_pos hc' (env "m")).ne'
      have hz := RealRule.rpow_ne_zero (.inl hm₁) hz₀
      have hz₁ : 0 < env "z" ∨ env "z" ≠ 0 ∧ ∃ k : ℤ, env "m" + 1 = k := .inr ⟨hz₀, hm₁.imp' (· + 1)
        fun k h => by
        rw [h]
        push_cast
        rfl⟩
      have hs : Real.sin (env "e" + env "f" * v) ≠ 0 := hF.1.elim (fun h => h.ne') fun h => h.1
      have hx' : 0 < Real.sin (env "e" + env "f" * v) * (env "z")⁻¹ ∨ Real.sin (env "e" + env "f" *
        v) * (env "z")⁻¹ ≠ 0 ∧ ∃ k : ℤ, env "m" = k :=
        .inr ⟨mul_ne_zero hs (inv_ne_zero hz₀), hm₁⟩
      refine ⟨hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), hE "m" (by decide) (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        linear_combination -(env "z" ^ (env "m" + 1)) * s₂
      · rw [Real.sqrt_sq (abs_nonneg _), RealRule.mul_inv_rpow_of_int hm₁, Real.rpow_add_one hz₀]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize Real.sin (env "e" + env "f" * v) ^ env "m" = L at *
        generalize env "z" ^ env "m" = Z at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination (L * T) * s₂ | linear_combination -(L * T) * s₂)⟩

theorem rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    substitutionHoldsForAllExponents_of_abstracted_expression (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 2) rfl)
      (by simp [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hm : ∃ k : ℤ, env "m" * 2⁻¹ = k := by
        simpa [abstractFunctionVariables, evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
      refine ⟨fun σ => env "z" * σ * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) * (env
        "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.elim (fun h => h.ne') fun h => h.1
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      have hm₁ := RealRule.exists_int_of_exists_half_int hm
      have k₀ := (Real.rpow_pos_of_pos hc' (env "m")).ne'
      refine ⟨hc, hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        exact s₂.symm
      · rw [RealRule.sq_rpow_sub hc', RealRule.rpow_even hm]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize |Real.cos (env "e" + env "f" * v)| ^ env "m" = K at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination T * s₂ | linear_combination -T * s₂)⟩

theorem rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    substitutionHoldsForAllExponents_of_abstracted_expression (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 2) rfl)
      (by simp [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hm : ∃ k : ℤ, env "m" * 2⁻¹ = k := by
        simpa [abstractFunctionVariables, evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
      refine ⟨fun σ => env "z" ^ (env "m" + 1) * σ * (env "f")⁻¹, fun v => Real.sin (env "e" + env
        "f" * v) * (env "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := by
        (try casesm* _ ∧ _)
        assumption
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      have hm₁ := RealRule.exists_int_of_exists_half_int hm
      have k₀ := (Real.rpow_pos_of_pos hc' (env "m")).ne'
      have hz := RealRule.rpow_ne_zero (.inl hm₁) hz₀
      have hz₁ : 0 < env "z" ∨ env "z" ≠ 0 ∧ ∃ k : ℤ, env "m" + 1 = k := .inr ⟨hz₀, hm₁.imp' (· + 1)
        fun k h => by
        rw [h]
        push_cast
        rfl⟩
      have hs : Real.sin (env "e" + env "f" * v) ≠ 0 := left_ne_zero_of_mul (hF.1.2.elim (fun h =>
        h.ne') fun h => h.1)
      have hx' : 0 < Real.sin (env "e" + env "f" * v) * (env "z")⁻¹ ∨ Real.sin (env "e" + env "f" *
        v) * (env "z")⁻¹ ≠ 0 ∧ ∃ k : ℤ, env "m" = k :=
        .inr ⟨mul_ne_zero hs (inv_ne_zero hz₀), hm₁⟩
      refine ⟨hc, hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), hE "m" (by decide) (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        linear_combination -(env "z" ^ (env "m" + 1)) * s₂
      · rw [RealRule.sq_rpow_add_one_div_two_eq_rpow_mul_self hc', RealRule.mul_inv_rpow_of_int hm₁, RealRule.mul_inv_rpow_of_int hm₁, Real.rpow_add_one
        hz₀, RealRule.rpow_even (u := Real.cos (env "e" + env "f" * v)) hm]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize |Real.cos (env "e" + env "f" * v)| ^ env "m" = K at *
        generalize Real.sin (env "e" + env "f" * v) ^ env "m" = L at *
        generalize env "z" ^ env "m" = Z at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination (L * T) * s₂ | linear_combination -(L * T) * s₂)⟩

theorem rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution.heads], fun E _ =>
    substitutionHoldsForAllExponents_of_abstracted_expression (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hm : ∃ k : ℤ, env "m" * 2⁻¹ = k := by
        simpa [abstractFunctionVariables, evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
          (List.mem_of_getElem? (i := 0) rfl))
      refine ⟨fun σ => env "z" * σ * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) * (env
        "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := hF.1.1.elim (fun h => h.ne') fun h => h.1
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
      have hc' := abs_pos.2 hc
      have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) ^ 2 = q
        * Real.sin (env "e" + env "f" * v) ^ 2 := fun q => by field_simp
      have z₂ : 1 + -1 * Real.sin (env "e" + env "f" * v) ^ 2 = |Real.cos (env "e" + env "f" * v)| ^
        2 := by
        rw [sq_abs]
        linarith
      rw [s₀, z₁, z₁, z₂]
      have hm₁ := RealRule.exists_int_of_exists_half_int hm
      have k₀ := (Real.rpow_pos_of_pos hc' (env "m")).ne'
      have z₃ : env "d" * env "z" * (Real.sin (env "e" + env "f" * v) * (env "z")⁻¹) = env "d" *
        Real.sin (env "e" + env "f" * v) := by field_simp
      rw [z₃]
      refine ⟨hc, hz₀, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _,
                hD.mul_const (env "z")⁻¹, mul_ne_zero hf₁ (inv_ne_zero hz₀), ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by decide)
        (by decide), Real.sqrt_sq_eq_abs]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        exact s₂.symm
      · rw [RealRule.sq_rpow_sub hc', RealRule.rpow_even hm]
        generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v) ^ 2) ^ env "p" = T at *
        generalize |Real.cos (env "e" + env "f" * v)| ^ env "m" = K at *
        generalize (env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = L at *
        generalize |Real.cos (env "e" + env "f" * v)| = A at *
        rw [s₁]
        field_simp
        first | linear_combination (L * T) * s₂ | linear_combination -(L * T) * s₂)⟩

theorem rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution.heads rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution.heads], fun E _ =>
    substitutionHolds_undefinedAtZerosOf_of_abstract (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution, SubtermCanBeAbstracted])
      (by simp [SubtermCanBeAbstracted]) (trig_substitution_holds_away_from_factor_zeros (a := "e") (b := "f") .cos (by decide) (by decide) (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 4)
        rfl))
      have hp : ¬ ∃ k : ℤ, env "p" = k := RealRule.not_int_of_sub_half_int (by
        simpa [abstractFunctionVariables, evalWithPowers, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one] using RealRule.exists_int_eval_eq_of_condition (H₀ _
          (List.mem_of_getElem? (i := 0) rfl)))
      refine ⟨hf₀, fun _ => env "z" * (env "f")⁻¹, fun v => Real.sin (env "e" + env "f" * v) *
        (Real.cos (env "e" + env "f" * v))⁻¹ * (env "z")⁻¹, fun v hc hF => ?_⟩
      dsimp only [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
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
      rw [z₁, z₄, z₃, z₂, RealRule.add_tan_sq_add_tan_pow_four_eq hc hsc]
      have x₃ := mul_pos x₁ hW₂
      refine ⟨⟨hc, hz₀⟩, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _, hD, hD₀,
                ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "a" (by decide) (by decide), hE "b" (by decide)
        (by decide), hE "p" (by decide) (by decide), hE "e" (by decide) (by decide), hE "f" (by
        decide) (by decide), inv_pow, RealRule.add_tan_sq_add_tan_pow_four_eq hc hsc]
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
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ = W at *
        field_simp)⟩

end

end OSR.Rubi
