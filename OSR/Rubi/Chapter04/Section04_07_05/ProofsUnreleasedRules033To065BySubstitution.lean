module

public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules017To071AndUnreleasedRules033To065
public import OSR.Toolkit.SubstitutionRule
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Toolkit.TrigExcluded
import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (T : TrigStrictDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.conditions rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.body
      rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.result rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.integrals rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF =>
    ⟨I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "e" = e, env "f" = f at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨hf, hd, hc⟩ := hcs
  obtain ⟨ht, hu⟩ := hF
  have h1 : ∀ v, 1 + c ^ 2 * (I.tan (e + f * v) * c⁻¹) ^ 2 = 1 + I.tan (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, c * (I.tan (e + f * v) * c⁻¹) = I.tan (e + f * v) := fun v => by field_simp
  have h3 := A.one_add_tan_sq_ne_zero ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, (T.hasStrictDerivAt_tan_linear A ht.self_of_nhds).mul_const _, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ht.mono fun v h => .inl (A.one_add_tan_sq_ne_zero h)⟩, hd, hu⟩, ?_, hd, .inl hf⟩
  field_simp

theorem rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.heads], fun E _ => rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution.heads], fun E _ => rubi04_07_05UnreleasedRule034FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (T : TrigStrictDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.conditions rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.body
      rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.result rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.integrals rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF =>
    ⟨-(I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹),
      -(env "f" * (1 + I.fn .cot (env "e" + env "f" * t) ^ 2)) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  simp [rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    K.pow_neg_one, K.pow_ofNat] at hcs hF ⊢
  generalize env "e" = e, env "f" = f at *
  generalize I.ext.fn "ff" [e, f] = c at *
  obtain ⟨hf, hd, hc⟩ := hcs
  obtain ⟨ht, hu⟩ := hF
  have h1 : ∀ v, 1 + c ^ 2 * (I.fn .cot (e + f * v) * c⁻¹) ^ 2 = 1 + I.fn .cot (e + f * v) ^ 2 :=
    fun v => by field_simp
  have h2 : ∀ v, c * (I.fn .cot (e + f * v) * c⁻¹) = I.fn .cot (e + f * v) := fun v => by field_simp
  have h3 := A.one_add_cot_sq_ne_zero ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, ?_, ⟨⟨hf, h3⟩, hc⟩,
    ⟨⟨hd, ht.mono fun v h => .inl (A.one_add_cot_sq_ne_zero h)⟩, hd, hu⟩, ?_, hd, .inl hf⟩
  · simpa using (T.hasStrictDerivAt_cot_linear A ht.self_of_nhds).mul_const c⁻¹
  · field_simp

theorem rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.heads rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.heads], fun E _ => rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.heads rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution.heads], fun E _ => rubi04_07_05UnreleasedRule033FunctionOfCotSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)⟩

end

/-! An unknown function of a trigonometric or hyperbolic function. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
  isolated_and_substitutionHolds_arbitrary_function_mul K (.cos A) A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ h => h) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_cofactor_away_from_zeros (.sin A) (fun _ _ => rfl) (by field_simp)⟩

theorem rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.heads rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.heads rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule057FunctionOfSinTimesCosSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.HoldsAwayFromExcludedPointsWithPowers I P :=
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

theorem rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.heads rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.heads rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule058FunctionOfCosTimesSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.x rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.conditions rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.body rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.result
      rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.integrals rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.substs :=
  substitutionHoldsForAllExponents_arbitrary_function K (fun _ _ => rfl) (by decide) fun env hc => by
    have hb0 : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "f") (by decide) (by decide)) hb0))
    exact ⟨_, _, _, _, fr, fr.step_one_of_quadratic_derivative K (.tan A) (fun _ _ h => h.2) (s.quadratic K (by simp))
      (by field_simp)⟩

theorem rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.heads rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution.heads], fun E _ =>
    rubi04_07_05UnreleasedRule065FunctionOfTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

end OSR.Rubi
