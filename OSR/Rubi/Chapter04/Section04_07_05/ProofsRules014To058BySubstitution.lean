module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
public import OSR.Toolkit.ConstantFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BracketMoves
import OSR.Toolkit.RealPowers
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

theorem rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.sin A) (fun _ _ => rfl) (by field_simp)⟩

theorem rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution.heads rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution.heads rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05Rule015FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.sin A) A.cos_ne_zero_of_sin_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.cos A) (fun _ _ => rfl) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution.heads rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution.heads rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05Rule016FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_for_unknown_function_away_from_cofactor_zeros K (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio_away_from_zeros K (.sin A) (fun _ _ => rfl) (fun _ _ h => ⟨A.cot_ne _ h.2,
      A.cot_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution.heads rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution.heads], fun E _ =>
    rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution.heads rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution.heads], fun E _ =>
    rubi04_07_05Rule019FunctionOfSinTimesCotSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_for_unknown_function_away_from_cofactor_zeros K (.sin A) A.cos_ne_zero_of_sin_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int (-1)) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio_away_from_zeros K (.cos A) (fun _ _ => rfl) (fun _ _ h => ⟨A.tan_ne _ h.2,
      A.tan_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution.heads rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution.heads rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule020FunctionOfCosTimesTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.x rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.conditions rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.body rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.result
      rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.integrals rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_derivative_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_one_add_mul_trig_sq (μ := 1) (.tan A) (fun _ _ h => h.2) (A.evalWithPowers_sec_sq_eq_one_add_tan_sq K) (by
      field_simp)⟩

theorem rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.heads rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.heads rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule023FunctionOfTanTimesSecSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.x rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.conditions rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.body rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.result
      rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.integrals rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_derivative_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_one_add_mul_trig_sq (μ := 1) (.cot A) (fun _ _ h => h.2) (A.evalWithPowers_csc_sq_eq_one_add_cot_sq K) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.heads rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.heads rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution.heads], fun E _ =>
    rubi04_07_05Rule025FunctionOfCotTimesCscSquaredSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.x rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.conditions rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.body rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.result
      rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.integrals rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.substs :=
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
    exact ⟨_, _, _, _, fr, fr.step_trig_neg_pow K (.tan A) (by decide) hn (fun _ _ h => h.2) (fun _ _
      => A.cot_eq_tan_inv _) (s.quadratic K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.heads rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.heads rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.x rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.conditions rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.body rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.result
      rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.integrals rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int (-1)) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_trig_neg_pow K (.cot A) (by decide) hn (fun _ _ h => h.2) (fun _ _
      => A.tan_eq_cot_inv _) (s.quadratic K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.heads rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.heads rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
      := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.sin A) (fun _ _ => rfl) (by field_simp)⟩

theorem rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution.heads rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution.heads rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05Rule037FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.sin A) A.cos_ne_zero_of_sin_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.cos A) (fun _ _ => rfl) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution.heads rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution.heads rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05Rule038FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_for_unknown_function_away_from_cofactor_zeros K (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio_away_from_zeros K (.sin A) (fun _ _ => rfl) (fun _ _ h => ⟨A.cot_ne _ h.2,
      A.cot_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution.heads rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution.heads], fun E _ =>
    rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution.heads rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution.heads], fun E _ =>
    rubi04_07_05Rule041FunctionOfSinTimesCotSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  substitution_holds_for_unknown_function_away_from_cofactor_zeros K (.sin A) A.cos_ne_zero_of_sin_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int (-1)) (.inv K (.mul (.var (m := "b") (by decide) (by decide))
      (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_ratio_away_from_zeros K (.cos A) (fun _ _ => rfl) (fun _ _ h => ⟨A.tan_ne _ h.2,
      A.tan_eq _⟩) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution.heads rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution.heads rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution.heads], fun E _ =>
    rubi04_07_05Rule042FunctionOfCosTimesTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.x rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.conditions rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.body rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.result
      rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.integrals rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.substs :=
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
    exact ⟨_, _, _, _, fr, fr.step_cofactor_odd_pow K (.sin A) (by decide) hn (fun _ _ => rfl) (fun _ h => ⟨h,
      rfl⟩) (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (.halfPred K (by decide) (by decide) hn) (by field_simp)⟩

theorem rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.heads rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.heads rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule045FunctionOfSinTimesCosPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.x rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.conditions rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.body rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.result
      rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.integrals rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.substs :=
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
    exact ⟨_, _, _, _, fr, fr.step_cofactor_odd_pow K (.sin A) (G := fun u => (I.cos u)⁻¹) (by decide) hn (fun _
      _ => A.sec_eq _) (fun _ h => ⟨fun h0 => h (by simp only [h0, inv_zero]), by rw [inv_zpow', show
      2 * (-j - 1) + 1 = -(2 * j + 1) by ring]⟩) (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (.halfPred_neg K (by
      decide) (by decide) hn) (by field_simp)⟩

theorem rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.heads rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.heads rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule046FunctionOfSinTimesSecPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.x rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.conditions rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.body rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.result
      rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.integrals rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_odd_pow K (.cos A) (by decide) hn (fun _ _ => rfl) (fun _ h => ⟨h,
      rfl⟩) (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.heads rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.heads rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule047FunctionOfCosTimesSinPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.x rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.conditions rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.body rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.result
      rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.integrals rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.mul (.int (-1)) s) (.inv K (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_odd_pow K (.cos A) (G := fun u => (I.sin u)⁻¹) (by decide) hn (fun _
      _ => A.csc_eq _) (fun _ h => ⟨fun h0 => h (by simp only [h0, inv_zero]), by rw [inv_zpow', show
      2 * (-j - 1) + 1 = -(2 * j + 1) by ring]⟩) (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (.halfPred_neg K (by
      decide) (by decide) hn) (by
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.heads rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.heads rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule048FunctionOfCosTimesCscPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.x rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.conditions rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.body rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.result
      rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.integrals rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.substs :=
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
    exact ⟨_, _, _, _, fr, fr.step_ratio_odd_pow K (.sin A) (by decide) hn (fun _ _ => A.cot_eq _) rfl
      (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          have hδn := zpow_ne_zero (2 * j + 1) hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.heads rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.heads rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule053FunctionOfSinTimesCotPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.x rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.conditions rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.body rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.result
      rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.integrals rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨j, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int (-1)) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_ratio_odd_pow K (.cos A) (by decide) hn (fun _ _ => A.tan_eq _) rfl
      (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (.halfPred K (by decide) (by decide) hn) (by
          have hδn := zpow_ne_zero (2 * j + 1) hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.heads rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.heads rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution.heads], fun E _ =>
    rubi04_07_05Rule054FunctionOfCosTimesTanPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.conditions
      rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.body rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.result rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.integrals := by
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_constant_quotient (by decide) (fun env hc x hF => ?_)
    fun env hc x y hx hy => ?_
  · simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow, pow_defined_iff_real, realWithHeads_lt] at hc hF ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂⟩ := hc
    obtain ⟨⟨hv, h⟩, hV⟩ := hF
    simp only [hk, hv, hk', true_and]
    obtain ⟨ha, d, d', -, e⟩ := h.nested_rule k hV h₁ h₂
    exact ⟨d, ⟨⟨.of_int_exponent ha k, h, hV.sub_int k⟩, d', d'.pow_ne⟩, e⟩
  · simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow, pow_defined_iff_real,
          realWithHeads_lt] at hc hx hy ⊢
    obtain ⟨⟨hk, k, hk'⟩, h₁, h₂⟩ := hc
    simp only [hk']
    rw [(hx.1.2.nested_rule k hx.2 h₁ h₂).2.2.2.1, (hy.1.2.nested_rule k hy.2 h₁ h₂).2.2.2.1]

theorem rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.heads rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.heads], fun E _ => rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting_holds_real_with_heads_aux E⟩

/-- The range of `rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting` over ℝ: the formula holds for all functions exactly for these parameters,
    if `d ≠ 0`,
provided the integrand has a value for some functions. -/
theorem rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting_holds_iff_exponents_in_range (env : String → ℝ) (hd : env "d" ≠ 0)
    (hv : ∃ (E : HeadInterpretation ℝ) (x : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update env "x" x) rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.body) :
    (∀ E : HeadInterpretation ℝ, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (.int (.fn "k" (.args
        [.var "n"]))) →
      ReductionHoldsAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.body rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.result
          rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting.integrals) ↔
        ((∃ i : ℤ, env "n" = i) ∨ (∃ i : ℤ, env "n" * env "p" * 2⁻¹ = i) ∨ (¬ ∃ i : ℤ,
            env "p" = i) ∨
          ∃ i : ℤ, (env "p" + 1) * 2⁻¹ = i) ∧
        ((∃ i : ℤ, env "n" = i) ∨ (∃ i : ℤ, env "n" * env "p" = i) ∨ (¬ ∃ i : ℤ, env "p" = i) ∨
          0 < env "a") := by
  constructor
  · intro h
    obtain ⟨E, x, hx⟩ := hv
    have hx := ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hx
    simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
        evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
        Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
        pow_defined_iff_real, realWithHeads_lt] at hx
    have hb : env "b" ≠ 0 := left_ne_zero_of_mul hx.1.2.ne_zero
    have ha : env "a" ≠ 0 := left_ne_zero_of_mul hx.2.ne_zero
    by_cases hn : ∃ i : ℤ, env "n" = i
    · exact ⟨.inl hn, .inl hn⟩
    by_cases hp : ∃ i : ℤ, env "p" = i
    swap
    · exact ⟨.inr (.inr (.inl hp)), .inr (.inr (.inl hp))⟩
    obtain ⟨j, hj⟩ := hp
    have key : 0 < env "a" * (-1) ^ env "p" → ∃ i : ℤ, env "n" * env "p" = i := by
      intro h0
      by_contra hnp
      let f : String → ℝ → ℝ := fun s _ =>
        if s = "k" then 0 else if s = "F" then -(env "b")⁻¹ else 1
      have e : ∀ y, env "b" * f "F" y = -1 := fun y => by
        simp only [f, String.reduceEq, ite_false, ite_true]
        rw [mul_neg, mul_inv_cancel₀ hb]
      have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
          (.fn "k" (.args [.var "n"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
          simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
            evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
            Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
            Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
            pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]; exact ⟨0, by
            simp [f]⟩)
      refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_integral_undefined (fun v => ?_) (fun v => ?_)
        (h (realFunctionsOfHeads f) hk)
      · simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined, e]
        exact ⟨.inr ⟨by norm_num, j, hj⟩, .inl h0⟩
      · simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined, e]
        exact fun hd => hnp (hd.exists_int_of_not_pos (by norm_num))
    rcases Int.even_or_odd j with hje | hjo
    · have ha0 : 0 < env "a" := by
        have h1 := hx.2.pos hn
        have h2 : 0 < (env "b" * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "F" [env "c" + env "d" * x]) ^
            env "p" := by
          rw [hj, Real.rpow_intCast]
          exact hje.zpow_pos hx.1.2.ne_zero
        exact pos_of_mul_pos_left h1 h2.le
      refine ⟨?_, .inr (.inr (.inr ha0))⟩
      obtain ⟨l, hl⟩ := key (by rw [RealPowerIsDefined.neg_one_even hj hje, mul_one]; exact ha0)
      rcases Int.even_or_odd l with ⟨r, hr⟩ | hlo
      · exact .inr (.inl ⟨r, by rw [hl, hr]; push_cast; ring⟩)
      exfalso
      let f : String → ℝ → ℝ := fun s y => if s = "k" then 0 else if s = "F" then
        if y = env "c" then (env "b")⁻¹ else -(env "b")⁻¹ else 1
      have ek : ∀ y, f "k" y = 0 := fun y => rfl
      have e₀ : env "b" * f "F" (env "c" + env "d" * 0) = 1 := by
        simp only [f, String.reduceEq, ite_false, ite_true, mul_zero, add_zero]
        exact mul_inv_cancel₀ hb
      have e₁ : ∀ v, v ≠ 0 → env "b" * f "F" (env "c" + env "d" * v) = -1 := fun v hv => by
        have : env "c" + env "d" * v ≠ env "c" := by simp [hd, hv]
        simp only [f, String.reduceEq, ite_false, ite_true, this]
        rw [mul_neg, mul_inv_cancel₀ hb]
      have z : env "n" + -1 * 0 = env "n" := by ring
      have hk : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (realFunctionsOfHeads f)) (PowerExtension.realWithHeads (realFunctionsOfHeads f)) env (.int
          (.fn "k" (.args [.var "n"]))) := ((InterpretationLaws.realWithHeads _).conditionHoldsWithPowers_iff_conditionHolds _ _).2 (by
          simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
            evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
            Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
            Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
            Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
            Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
            pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]; exact ⟨0, by
            simp [f]⟩)
      refine (InterpretationLaws.realWithHeads (realFunctionsOfHeads f)).not_reductionHoldsAt_of_factor_jump (c₀ := env "a" ^ env "n")
        (c₁ := -env "a" ^ env "n") (by decide) (fun v => ?_)
        (by have := Real.rpow_pos_of_pos ha0 (env "n"); linarith) ?_ (fun v hv => ?_)
        (h (realFunctionsOfHeads f) hk)
      · simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined]
        rcases eq_or_ne v 0 with rfl | hv
        · rw [e₀]
          exact ⟨.inl one_pos, .inl (by rw [Real.one_rpow, mul_one]; exact ha0)⟩
        · rw [e₁ v hv]
          exact ⟨.inr ⟨by norm_num, j, hj⟩,
            .inl (by rw [RealPowerIsDefined.neg_one_even hj hje, mul_one]; exact ha0)⟩
      · simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined, ek, e₀, z]
        rw [Real.one_rpow, Real.one_rpow, Real.rpow_zero, mul_one, one_mul, inv_one, mul_one]
      · simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
          evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt, withHeadInterpretation_realFunctionsOfHeads_fn_apply, realFunctionsOfHeads_fn_defined, ek, e₁ v hv, z]
        rw [RealPowerIsDefined.neg_one_even hj hje, RealPowerIsDefined.neg_one_odd ((mul_comm _ _).trans hl) hlo,
          Real.rpow_zero, mul_one, one_mul, inv_neg, inv_one, mul_neg, mul_one]
    · refine ⟨.inr (.inr (.inr ?_)), ?_⟩
      · obtain ⟨r, hr⟩ := hjo
        exact ⟨r + 1, by rw [hj, hr]; push_cast; ring⟩
      · rcases lt_or_gt_of_ne ha with h0 | h0
        · exact .inr (.inl (key (by rw [RealPowerIsDefined.neg_one_odd hj hjo]; linarith)))
        · exact .inr (.inr (.inr h0))
  · intro h E hk t hF
    refine rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting_holds_real_with_heads_aux E env (fun c hc => ?_) t hF
    simp only [rubi04_07_05Rule014PowerOfFunctionOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hk
    · refine ((InterpretationLaws.realWithHeads E).conditionHoldsWithPowers_iff_conditionHolds _ _).2 ?_
      simpa only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
          DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt] using h.1
    · refine ((InterpretationLaws.realWithHeads E).conditionHoldsWithPowers_iff_conditionHolds _ _).2 ?_
      simpa only [AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
          DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
          Int.reduceLT, forall_const, forall_true_left, zpow_neg_one, Int.cast_neg, Int.cast_one,
          Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero, one_ne_zero, realWithHeads_pow,
          pow_defined_iff_real, realWithHeads_lt] using h.2

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.conditions rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.body rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.result rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "c" = c, env "a" = a, env "b" = b, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  have hdv : I.ext.fnDefined "v" [x] := hF.2.1
  simp only [hdu, hdv, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  generalize I.ext.fn "v" [x] = v₀ at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) + 1 := by linear_combination 2 * hi1
  have hz1 : I.cos (c * (a + b * x)) ^ (2 * k1 + 1) = (I.cos (c * (a + b * x)) ^ k1) ^ 2 * I.cos
      (c * (a + b * x)) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ hF) 2 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.cos (c * (a + b * x))) (e := 2 * (k1 : 𝕜) + 1) (r := (I.cos (c *
      (a + b * x)) ^ k1) ^ 2 * I.cos (c * (a + b * x))) (2 * k1 + 1) (L.pow.ne_zero _ _ hF)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  ring

theorem rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.heads rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.heads], fun E _ => rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.heads rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion.heads], fun E _ => rubi04_07_05Rule057FunctionTimesSumOfFunctionAndCosExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.conditions rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.body rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.result rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "c" = c, env "a" = a, env "b" = b, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  have hdv : I.ext.fnDefined "v" [x] := hF.2.1
  simp only [hdu, hdv, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  generalize I.ext.fn "v" [x] = v₀ at *
  obtain ⟨⟨k1, hi1⟩, H1, H2, H3, H4⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) + 1 := by linear_combination 2 * hi1
  have hz1 : I.sin (c * (a + b * x)) ^ (2 * k1 + 1) = (I.sin (c * (a + b * x)) ^ k1) ^ 2 * I.sin
      (c * (a + b * x)) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ hF) 2 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := I.sin (c * (a + b * x))) (e := 2 * (k1 : 𝕜) + 1) (r := (I.sin (c *
      (a + b * x)) ^ k1) ^ 2 * I.sin (c * (a + b * x))) (2 * k1 + 1) (L.pow.ne_zero _ _ hF)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, and_true]
  refine ⟨hp1.1, ?_⟩
  ring

theorem rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.heads rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.heads], fun E _ => rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.heads rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion.heads], fun E _ => rubi04_07_05Rule058FunctionTimesSumOfFunctionAndSinExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated.heads rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated.heads rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule035TwoPowersOfFunctionOfLinearUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated.heads rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

theorem rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated.heads rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule036ThreePowersOfFunctionOfLinearUnevaluated.heads], fun _ _ => same_integral (by decide) fun _ h => ⟨h, rfl⟩⟩

end

end OSR.Rubi
