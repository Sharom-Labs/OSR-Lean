module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedRules019To020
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

theorem rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.x rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.conditions rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.body rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.result
      rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.integrals rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.substs :=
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
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    have hE : evalWithPowers I P _ (.app1 .sec _) = _ := (congrArg (I.fn .sec) hφ).trans (A.sec_eq _)
    have hq2 := A.cos_sq_eq_inv_one_add_tan_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl) (.mul
      hq1 (S.trig_pow_up_to_power_quotient K hT hm (by decide)) (EqualValues.equalValuesUpToPowerQuotient (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1 hq2 hE hn (.half K (S.hasIntegerValue_variable (m := "n") hn
      (by decide)) (jn) (by ring)) (by ring)))) (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1
      hq2 hE hn2 (S.hasIntegerValue_variable (m := "n") hn (by decide)) (by ring)))) (S.var (by decide)) (by
      decide)))) (by simp))

theorem rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.heads rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.heads rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution.heads], fun E _ =>
    rubi04_05_09Rule019TanPowerTimesPowerOfTrinomialInSecSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- Source rule #26 uses `sec` in the final input term, but the cotangent substitution
requires `csc` there. This variant changes only that term. -/
def rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected : CalculusRule := { rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitution with
  id := "integration.rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .csc (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  description := "RUBI 4.5.9 #26 with csc in the last input term" }

/-- The corrected rule uses no registered heads. -/
def rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads : List HeadSemantics := []

theorem rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.x rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.conditions rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.body rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.result
      rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.integrals rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hb0 : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) (.pow_succ K s hδ (by decide) (by decide) hm)) (.inv K (.var (m := "e") (by decide) (by decide))
      hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.sin) (evalWithPowers I P env (.fn "f" (.args
      [.var "d", .var "e"])) ^ (2 * jm : ℤ)) (.cot A) (by push_cast; field_simp) (fun _ h => A.cot_of _ h) (fun
      _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.sin _ ≠ 0 := fr.sin_ne_zero_of_cot_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .cot _) = _ := congrArg (I.fn .cot) hφ
    have hE : evalWithPowers I P _ (.app1 .csc _) = _ := (congrArg (I.fn .csc) hφ).trans (A.csc_eq _)
    have hq2 := A.sin_sq_eq_inv_one_add_cot_sq _ hC0
    exact EqualValuesUpToFactor.congr (by simp only [mul_one]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl) (.mul
      hq1 (S.trig_pow_up_to_power_quotient K hT hm (by decide)) (EqualValues.equalValuesUpToPowerQuotient (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1 hq2 hE hn (.half K (S.hasIntegerValue_variable (m := "n") hn
      (by decide)) (jn) (by ring)) (by ring)))) (.app2 _ (S.var (by decide)) (S.sec_even_pow_eq_one_add_sq_pow K rfl hq1
      hq2 hE hn2 (S.hasIntegerValue_variable (m := "n") hn (by decide)) (by ring)))) (S.var (by decide)) (by
      decide)))) (by simp))

/-- Instance: `d = π/6`, `m = n = 2`, `n2 = 4`, `a = b = c = e = p = f(d,e) = 1`, at `x = 0`. -/
theorem rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads], fun E _ =>
    rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

/-- The same instance as for the real proof also works over ℂ. -/
theorem rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected.heads], fun E _ =>
    rubi04_05_09Rule020CotPowerTimesPowerOfSumOfCscAndSecSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


end

end OSR.Rubi
