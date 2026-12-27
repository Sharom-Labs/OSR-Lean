module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules017To071AndUnreleasedRules033To065
public import OSR.Toolkit.TrigSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigExcluded
import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! An unknown function of a trigonometric or hyperbolic function. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (hO : ∀ u, IsOpenMapAt (I.fn .sinh) u) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.x rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.conditions rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.body rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.result
      rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.integrals rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_derivative_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor (.sinh A) hO (fun _ _ => rfl) (by field_simp)⟩

theorem rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.heads rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.heads], fun E _ =>
    rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (IsOpenMapAt.real_sinh E)⟩

theorem rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.heads rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution.heads], fun E _ =>
    rubi04_07_05Rule017FunctionOfSinhTimesCoshSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (IsOpenMapAt.complex_sinh E)⟩

theorem rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.sinh A) A.cosh_ne_zero_of_sinh_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => ⟨h, A.sinh_def _⟩) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.cosh A) (fun _ _ => rfl) (by field_simp)⟩

theorem rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution.heads rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution.heads], fun E _ =>
    rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution.heads rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution.heads], fun E _ =>
    rubi04_07_05Rule018FunctionOfCoshTimesSinhSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (hO : ∀ u, IsOpenMapAt (I.fn .sinh) u) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.x rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.conditions rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.body rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.result
      rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.integrals rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio K (.sinh A) hO (fun _ _ h => ⟨A.coth_ne _ h.2, A.coth_eq
      _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.heads rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.heads], fun E _ =>
    rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (IsOpenMapAt.real_sinh E)⟩

theorem rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.heads rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution.heads], fun E _ =>
    rubi04_07_05Rule021FunctionOfSinhTimesCothSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (IsOpenMapAt.complex_sinh E)⟩

theorem rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_for_unknown_function_away_from_cofactor_zeros K (.sinh A) A.cosh_ne_zero_of_sinh_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => ⟨h, A.sinh_def _⟩) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio_away_from_zeros K (.cosh A) (fun _ _ => rfl) (fun _ _ h => ⟨A.tanh_ne _
      h.2, A.tanh_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution.heads rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution.heads], fun E _ =>
    rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution.heads rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution.heads], fun E _ =>
    rubi04_07_05Rule022FunctionOfCoshTimesTanhSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.x rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.conditions rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.body rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.result
      rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.integrals rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_derivative_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_one_add_mul_trig_sq (μ := 1) (.tan A) (fun _ _ h => h.2) (A.evalWithPowers_inv_cos_sq_eq_one_add_tan_sq K)
      (by field_simp)⟩

theorem rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.heads rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.heads rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule024FunctionOfTanOverCosSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.x rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.conditions rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.body rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.result
      rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.integrals rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_derivative_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_one_add_mul_trig_sq (μ := 1) (.cot A) (fun _ _ h => h.2) (A.evalWithPowers_inv_sin_sq_eq_one_add_cot_sq K)
      (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.heads rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.heads rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule026FunctionOfCotOverSinSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.x rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.conditions rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.body rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.result
      rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.integrals rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_derivative_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_one_add_mul_trig_sq (μ := 1) (.tanh A) (fun _ _ h => h.2) (A.evalWithPowers_sech_sq_eq_one_sub_tanh_sq K)
      (by field_simp)⟩

theorem rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.heads rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.heads rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule027FunctionOfTanhTimesSechSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.x rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.conditions rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.body rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.result
      rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.integrals rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_derivative_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_one_add_mul_trig_sq (μ := -1) (.coth A) (fun _ _ h => h.2) (A.evalWithPowers_csch_sq_eq_coth_sq_sub_one K)
      (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.heads rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.heads rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule028FunctionOfCothTimesCschSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.x rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.conditions rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.body rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.result
      rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.integrals rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_trig_neg_pow K (.tanh A) (by decide) hn (fun _ _ h => h.2) (fun _
      _ => A.coth_eq_tanh_inv _) (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.heads rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.heads rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.x rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.conditions rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.body rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.result
      rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.integrals rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_trig_neg_pow K (.coth A) (by decide) hn (fun _ _ h => h.2) (fun _
      _ => A.tanh_eq_coth_inv _) (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.heads rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.heads rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule033FunctionOfCotSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule033FunctionOfCotSubstitution.x rubi04_07_05Rule033FunctionOfCotSubstitution.conditions rubi04_07_05Rule033FunctionOfCotSubstitution.body rubi04_07_05Rule033FunctionOfCotSubstitution.result
      rubi04_07_05Rule033FunctionOfCotSubstitution.integrals rubi04_07_05Rule033FunctionOfCotSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_one_of_quadratic_derivative K (.cot A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule033FunctionOfCotSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule033FunctionOfCotSubstitution.heads rubi04_07_05Rule033FunctionOfCotSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule033FunctionOfCotSubstitution.heads], fun E _ =>
    rubi04_07_05Rule033FunctionOfCotSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule033FunctionOfCotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule033FunctionOfCotSubstitution.heads rubi04_07_05Rule033FunctionOfCotSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule033FunctionOfCotSubstitution.heads], fun E _ =>
    rubi04_07_05Rule033FunctionOfCotSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule034FunctionOfTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule034FunctionOfTanSubstitution.x rubi04_07_05Rule034FunctionOfTanSubstitution.conditions rubi04_07_05Rule034FunctionOfTanSubstitution.body rubi04_07_05Rule034FunctionOfTanSubstitution.result
      rubi04_07_05Rule034FunctionOfTanSubstitution.integrals rubi04_07_05Rule034FunctionOfTanSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_one_of_quadratic_derivative K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by field_simp)⟩

theorem rubi04_07_05Rule034FunctionOfTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule034FunctionOfTanSubstitution.heads rubi04_07_05Rule034FunctionOfTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule034FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule034FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule034FunctionOfTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule034FunctionOfTanSubstitution.heads rubi04_07_05Rule034FunctionOfTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule034FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule034FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (hO : ∀ u, IsOpenMapAt (I.fn .sinh) u) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.x rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.conditions rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.body rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.result
      rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.integrals rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_derivative_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor (.sinh A) hO (fun _ _ => rfl) (by field_simp)⟩

theorem rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.heads rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.heads], fun E _ =>
    rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (IsOpenMapAt.real_sinh E)⟩

theorem rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.heads rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution.heads], fun E _ =>
    rubi04_07_05Rule039FunctionOfSinhTimesCoshSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (IsOpenMapAt.complex_sinh E)⟩

theorem rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.sinh A) A.cosh_ne_zero_of_sinh_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => ⟨h, A.sinh_def _⟩) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.cosh A) (fun _ _ => rfl) (by field_simp)⟩

theorem rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution.heads rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution.heads], fun E _ =>
    rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution.heads rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution.heads], fun E _ =>
    rubi04_07_05Rule040FunctionOfCoshTimesSinhSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (hO : ∀ u, IsOpenMapAt (I.fn .sinh) u) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.x rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.conditions rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.body rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.result
      rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.integrals rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio K (.sinh A) hO (fun _ _ h => ⟨A.coth_ne _ h.2, A.coth_eq
      _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.heads rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.heads], fun E _ =>
    rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (IsOpenMapAt.real_sinh E)⟩

theorem rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.heads rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution.heads], fun E _ =>
    rubi04_07_05Rule043FunctionOfSinhTimesCothSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (IsOpenMapAt.complex_sinh E)⟩

theorem rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_for_unknown_function_away_from_cofactor_zeros K (.sinh A) A.cosh_ne_zero_of_sinh_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => ⟨h, A.sinh_def _⟩) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio_away_from_zeros K (.cosh A) (fun _ _ => rfl) (fun _ _ h => ⟨A.tanh_ne _
      h.2, A.tanh_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution.heads rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution.heads], fun E _ =>
    rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution.heads rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution.heads], fun E _ =>
    rubi04_07_05Rule044FunctionOfCoshTimesTanhSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.x rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.conditions rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.body rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.result
      rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.integrals rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_odd_pow K (.sinh A) (by decide) hn (fun _ _ => rfl) (fun _ h => ⟨h,
      rfl⟩) (s.quadratic K (by simp)) (.halfPred K (by decide) (by decide) hn) (by field_simp)⟩

theorem rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.heads rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.heads rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.x rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.conditions rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.body rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.result
      rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.integrals rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_odd_pow K (.sinh A) (G := fun u => (I.fn .cosh u)⁻¹) (by decide) hn
      (fun _ _ => A.sech_eq _) (fun _ h => ⟨fun h0 => h (by simp only [h0, inv_zero]), by rw
      [inv_zpow', show 2 * (-j - 1) + 1 = -(2 * j + 1) by ring]⟩) (s.quadratic K (by simp))
      (.halfPred_neg K (by decide) (by decide) hn) (by field_simp)⟩

theorem rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.heads rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.heads rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.x rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.conditions rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.body rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.result
      rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.integrals rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_odd_pow K (.cosh A) (by decide) hn (fun _ _ => rfl) (fun _ h => ⟨h,
      rfl⟩) (s.quadratic K (by simp)) (.halfPred K (by decide) (by decide) hn) (by field_simp)⟩

theorem rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.heads rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.heads rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule051FunctionOfCoshTimesSinhPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.x rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.conditions rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.body rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.result
      rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.integrals rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_odd_pow K (.cosh A) (G := fun u => (I.fn .sinh u)⁻¹) (by decide) hn
      (fun _ _ => A.csch_eq _) (fun _ h => ⟨fun h0 => h (by simp only [h0, inv_zero]), by rw
      [inv_zpow', show 2 * (-j - 1) + 1 = -(2 * j + 1) by ring]⟩) (s.quadratic K (by simp))
      (.halfPred_neg K (by decide) (by decide) hn) (by field_simp)⟩

theorem rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.heads rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.heads rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule052FunctionOfCoshTimesCschPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.x rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.conditions rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.body rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.result
      rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.integrals rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_ratio_odd_pow K (.sinh A) (by decide) hn (fun _ _ => A.coth_eq _)
      rfl (s.quadratic K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          have hδn := zpow_ne_zero (2 * j + 1) hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.heads rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.heads rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.x rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.conditions rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.body rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.result
      rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.integrals rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_ratio_odd_pow K (.cosh A) (by decide) hn (fun _ _ => A.tanh_eq _)
      rfl (s.quadratic K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          have hδn := zpow_ne_zero (2 * j + 1) hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.heads rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.heads rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule056FunctionOfCoshTimesTanhPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.sin A) (fun _ _ => rfl) (by field_simp)⟩

theorem rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution.heads rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution.heads rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05Rule059FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.sin A) A.cos_ne_zero_of_sin_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.cos A) (fun _ _ => rfl) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution.heads rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution.heads rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05Rule060FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule070FunctionOfTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule070FunctionOfTanSubstitution.x rubi04_07_05Rule070FunctionOfTanSubstitution.conditions rubi04_07_05Rule070FunctionOfTanSubstitution.body rubi04_07_05Rule070FunctionOfTanSubstitution.result
      rubi04_07_05Rule070FunctionOfTanSubstitution.integrals rubi04_07_05Rule070FunctionOfTanSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_one_of_quadratic_derivative K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by field_simp)⟩

theorem rubi04_07_05Rule070FunctionOfTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule070FunctionOfTanSubstitution.heads rubi04_07_05Rule070FunctionOfTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule070FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule070FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule070FunctionOfTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule070FunctionOfTanSubstitution.heads rubi04_07_05Rule070FunctionOfTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule070FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule070FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

end OSR.Rubi
