module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_08.StatedRules001To004
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TanCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.x rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.conditions rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.body rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.result
      rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.integrals rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ := exists_even_int_eq_parameter K (n := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jq, hq⟩ := exists_even_int_eq_parameter K (n := "q") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 7) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 6) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "e") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.sin) 1 (.cot A) (by
          push_cast
          field_simp)
      (fun _ h => A.cot_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.sin _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hS : evalWithPowers I P _ (.app1 .cos _) = _ := (congrArg I.cos hφ).trans (A.cos_eq_cot_mul_sin _ hC0)
    have hq2 := A.sin_sq_eq_inv_one_add_cot_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.mul_power_left hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC hm) (.pow K (.add (.add (.mul_pow_raising_quotient_exponent K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (EqualValues.equalValuesUpToPowerQuotient (S.var (by decide))) (.half K (S.hasIntegerValue_variable (m := "p") hp (by decide)) (jp) (by
      ring))) (S.coefficient K (S.var (by decide)) hp (by decide) (S.sin_even_pow_up_to_power_quotient K hq2 hS hp (by
      decide))) (by ring)) (.mul_pow_raising_quotient_exponent K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl) (.mul_power_right hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC
      hq) (EqualValues.equalValuesUpToPowerQuotient (S.var (by decide)))) (.add (.half K (S.hasIntegerValue_variable (m := "p") hp (by decide)) (jp)
      (by ring)) (.half K (.mul (.lit (-1)) (S.hasIntegerValue_variable (m := "q") hq (by decide))) ((-1) * jq) (by
      ring)))) (by ring)) hn (S.off "n" (by decide)))) (.add (.add (.half K (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (jm) (by ring)) (.half K (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m
      := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by ring))

theorem rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.heads rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.heads], fun E _ =>
    rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.heads rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution.heads], fun E _ =>
    rubi04_01_08Rule003SinPowerTimesPowerOfSumOfCosAndSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.x rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.conditions rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.body rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.result
      rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.integrals rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jp, hp⟩ := exists_even_int_eq_parameter K (n := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jq, hq⟩ := exists_even_int_eq_parameter K (n := "q") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 7) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 6) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "e") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [one_zpow, one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (.mul_power_left hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC hm) (.pow K (.add (.add (.mul_pow_raising_quotient_exponent K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (EqualValues.equalValuesUpToPowerQuotient (S.var (by decide))) (.half K (S.hasIntegerValue_variable (m := "p") hp (by decide)) (jp) (by
      ring))) (S.coefficient K (S.var (by decide)) hp (by decide) (S.sin_even_pow_up_to_power_quotient K hq2 hS hp (by
      decide))) (by ring)) (.mul_pow_raising_quotient_exponent K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl) (.mul_power_right hq1 (S.cos_even_pow_eq_inv_zpow K hq2 hC
      hq) (EqualValues.equalValuesUpToPowerQuotient (S.var (by decide)))) (.add (.half K (S.hasIntegerValue_variable (m := "p") hp (by decide)) (jp)
      (by ring)) (.half K (.mul (.lit (-1)) (S.hasIntegerValue_variable (m := "q") hq (by decide))) ((-1) * jq) (by
      ring)))) (by ring)) hn (S.off "n" (by decide)))) (.add (.add (.half K (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (jm) (by ring)) (.half K (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m
      := "p") hp (by decide))) (jn * jp) (by ring))) (.lit 1)) (by ring))

theorem rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.heads rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.heads], fun E _ =>
    rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.heads rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution.heads], fun E _ =>
    rubi04_01_08Rule004CosPowerTimesPowerOfSumOfSinAndCosSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

end OSR.Rubi
