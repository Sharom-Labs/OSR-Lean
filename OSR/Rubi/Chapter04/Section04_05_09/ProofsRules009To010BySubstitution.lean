module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules007To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TanCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.x rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.conditions rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.body rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.result
      rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.integrals rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hb0 : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.pow_succ K s hδ (by decide) (by decide) hm) (.inv K (.var (m := "e") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) (evalWithPowers I P env (.fn "f" (.args
      [.var "d", .var "e"])) ^ (2 * jm : ℤ)) (.tan A) (by field_simp) (fun _ h => A.tan_of _ h) (fun
      _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .sin _) = _ := (congrArg I.sin hφ).trans (A.sin_eq_tan_mul_cos _ hC0)
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl) (.mul hq1
      (S.sin_even_pow_up_to_power_quotient K hq2 hS hm (by decide)) (EqualValues.equalValuesUpToPowerQuotient (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1 hq2 hE hn (.half K (S.hasIntegerValue_variable (m := "n") hn
      (by decide)) (jn) (by ring)) (by ring)))) (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1
      hq2 hE hn2 (S.hasIntegerValue_variable (m := "n") hn (by decide)) (by ring)))) (S.var (by decide)) (by
      decide)))) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1)) (by
      ring))

theorem rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.heads rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.heads rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_09Rule009SinPowerTimesPowerOfTrinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.x rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.conditions rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.body rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.result
      rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.integrals rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hb0 : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) (.pow_succ K s hδ (by decide) (by decide) hm)) (.inv K (.var (m := "e") (by
      decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.sin) (evalWithPowers I P env (.fn "f" (.args
      [.var "d", .var "e"])) ^ (2 * jm : ℤ)) (.cot A) (by
          push_cast
          field_simp)
      (fun _ h => A.cot_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.sin _ ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hS : evalWithPowers I P _ (.app1 .cos _) = _ := (congrArg I.cos hφ).trans (A.cos_eq_cot_mul_sin _ hC0)
    have hE : evalWithPowers I P _ (.app1 .csc _) = _ := (congrArg (I.fn .csc) hφ).trans (A.csc_eq _)
    have hq2 := A.sin_sq_eq_inv_one_add_cot_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_pow K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl) (.mul hq1
      (S.sin_even_pow_up_to_power_quotient K hq2 hS hm (by decide)) (EqualValues.equalValuesUpToPowerQuotient (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1 hq2 hE hn (.half K (S.hasIntegerValue_variable (m := "n") hn
      (by decide)) (jn) (by ring)) (by ring)))) (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1
      hq2 hE hn2 (S.hasIntegerValue_variable (m := "n") hn (by decide)) (by ring)))) (S.var (by decide)) (by
      decide)))) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1)) (by
      ring))

theorem rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.heads rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.heads], fun E _ =>
    rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.heads rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution.heads], fun E _ =>
    rubi04_05_09Rule010CosPowerTimesPowerOfTrinomialInCscSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

end OSR.Rubi
