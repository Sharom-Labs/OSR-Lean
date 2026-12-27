module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules024To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TanCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.x rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.conditions rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.body rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.result
      rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.integrals rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    exact EqualValuesUpToFactor.congr (by simp only [one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (EqualValues.equalValuesUpToPowerQuotient (.app2 _ (.app2 _ (.pow (.app2 _ (S.var (by decide)) (S.scaled hT (S.var (by
      decide)))) (S.var (by decide)) (by decide)) (.pow (.app2 _ (S.var (by decide)) (S.scaled hT
      (S.var (by decide)))) (S.var (by decide)) (by decide))) (.app2 _ (.app2 _ (S.var (by decide))
      (S.scaled hT (S.var (by decide)))) (S.mul_trig_pow_eq_scaled_variable_pow K hT (S.var (by decide)) 2)))) (by simp))

theorem rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.heads rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.heads], fun E _ =>
    rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.heads rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution.heads], fun E _ =>
    rubi04_03_04_02Rule024TwoPowersOfLinearInTanTimesQuadraticInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.x rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.conditions rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.body rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.result
      rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.integrals rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_quadratic_derivative (C := I.cos) 1 (.tan A) (by field_simp) (fun _
      h => A.tan_of _ h) (fun _ _ h h₁ => ⟨h, h₁⟩) fun v hF => ?_⟩
    have hC0 : I.cos _ ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hC0, fun S hφ hq1 => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .tan _) = _ := congrArg (I.tan) hφ
    exact EqualValuesUpToFactor.congr (by simp only [one_mul]) (EqualValuesUpToPowerQuotient.equalValuesUpToFactor_div_base K hq1 (S.one_add_sq_mul_sq_defined_and_eq K rfl)
      (EqualValues.equalValuesUpToPowerQuotient (.app2 _ (.app2 _ (.pow (.app2 _ (S.var (by decide)) (S.scaled hT (S.var (by
      decide)))) (S.var (by decide)) (by decide)) (.pow (.app2 _ (S.var (by decide)) (S.scaled hT
      (S.var (by decide)))) (S.var (by decide)) (by decide))) (.app2 _ (S.var (by decide))
      (S.mul_trig_pow_eq_scaled_variable_pow K hT (S.var (by decide)) 2)))) (by simp))

theorem rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.heads rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.heads rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_04_02Rule025TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

end OSR.Rubi
