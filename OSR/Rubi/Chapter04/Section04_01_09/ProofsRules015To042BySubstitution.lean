module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedRules011To042
public import OSR.Toolkit.PositiveFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions by sin, cos, tan, and cot. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.x rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.conditions rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.body rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.result
      rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.integrals rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      s (.inv K (.var (m := "e") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_cofactor_derivative 1 (.sin A) (by field_simp) (fun _ h => h) fun v
      hF => ?_⟩
    have hc0 : I.cos _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hC : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hq := (HasCofactorDerivative.sin A).sq (env "d" + env "e" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by
      decide)))) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (.var_of_eq (hc _
      (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedWithPowers]) (by simp [evalWithPowers]))
      (by decide)))) (S.var (by decide)) (by decide)))

theorem rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.heads rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.heads rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_09Rule015CosPowerTimesPowerOfTrinomialInSinSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.x rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.conditions rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.body rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.result
      rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.integrals rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.substs :=
  substitutionHoldsForAllExponents_const_mul_apply_linear (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hb0 : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hb0 hδ s (.mul
      (.mul (.int (-1)) s) (.inv K (.var (m := "e") (by decide) (by decide)) hb0))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fr.exists_strict_deriv_and_equalValues_of_cofactor_derivative 1 (.cos A) (by
          push_cast
          field_simp)
      (fun _ h => h) fun v hF => ?_⟩
    have hc0 : I.sin _ ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hc0, fun S hφ => ?_⟩
    have hT : evalWithPowers I P _ (.app1 .cos _) = _ := congrArg I.cos hφ
    have hC : evalWithPowers I P _ (.app1 .sin _) = _ := congrArg I.sin hφ
    have hq := (HasCofactorDerivative.cos A).sq (env "d" + env "e" * v)
    rw [one_mul]
    exact (.mul_right (S.odd K hq hC hm (by decide)) (.pow (.app2 _ (.app2 _ (S.var (by decide))
      (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (S.var (by decide)) (by
      decide)))) (.app2 _ (S.var (by decide)) (.pow (S.scaled hT (S.var (by decide))) (.var_of_eq (hc _
      (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedWithPowers]) (by simp [evalWithPowers]))
      (by decide)))) (S.var (by decide)) (by decide)))

theorem rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.heads rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.heads], fun E _ =>
    rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.heads rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution.heads], fun E _ =>
    rubi04_01_09Rule016SinPowerTimesPowerOfTrinomialInCosSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (G : PowerAlgebraLaws I P) (Z : PositiveFactor I P) :
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.x rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.conditions rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.body rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.result
      rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.integrals rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 5) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 12) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide)) (.inv K (.var (m := "e") (by
      decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalWithPowers I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), I.tan u, hδ, (Z.pow_ne K G hz hδ),
      (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * I.tan u)
      (I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have fs : I.tan u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      I.tan u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg I.tan hφ).trans (by simp [MonomialBases.monomial,
      hc', ht])
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.div_factor_right (.mul_power_right (m :=
      "n") K vsin hn (.of_equalValues (S.var (by decide)))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn
      (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m :=
      "n") hn (by decide)) (jn) (by ring)))) (.div_factor_right (.mul_power_right (m := "n2") K vsin hn2 (.of_equalValues
      (S.var (by decide)))) (.pow K (.scaled S fs) (.mul (.lit 2) (S.hasIntegerValue_variable (m := "n") hn (by
      decide))))) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)) hp
      (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.add
      (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (.lit 1)))
      (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads, rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (Toolkit.PowerAlgebraLaws.real_with_heads E) (PositiveFactor.realWithHeads E)⟩

theorem rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected.heads, rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_09Rule031TanPowerTimesPowerOfTrinomialInSinSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PositiveFactor.complexWithHeads E)⟩

theorem rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (G : PowerAlgebraLaws I P) (Z : PositiveFactor I P) :
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.x rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.conditions rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.body rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.result
      rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.integrals rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 5) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 12) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (.mul (.int (-1)) (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide))) (.inv K
      (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "n" (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_cot_occurs A (by decide) hF
    refine ⟨hsin, hsin, evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalWithPowers I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), (I.fn .cot) u, hδ, (Z.pow_ne K G hz hδ),
      (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * (I.fn .cot)
      u) ((I.fn .cot) u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = (I.fn .cot) u := congrArg ((I.fn .cot)) hφ
    have fs : (I.fn .cot) u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      (I.fn .cot) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcot : evalWithPowers I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg (I.fn .cot) hφ).trans (by simp
      [MonomialBases.monomial, hc', ht])
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.cos hφ).trans (by
          rw [A.cos_eq_cot_mul_sin _ hsin]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.div_factor_right (.mul_power_right (m :=
      "n") K vcos hn (.of_equalValues (S.var (by decide)))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn
      (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m :=
      "n") hn (by decide)) (jn) (by ring)))) (.div_factor_right (.mul_power_right (m := "n2") K vcos hn2 (.of_equalValues
      (S.var (by decide)))) (.pow K (.scaled S fs) (.mul (.lit 2) (S.hasIntegerValue_variable (m := "n") hn (by
      decide))))) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)) hp
      (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1) (.add
      (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by decide))) (.lit 1)))
      (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads, rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitution.heads], fun E _ =>
    rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (Toolkit.PowerAlgebraLaws.real_with_heads E) (PositiveFactor.realWithHeads E)⟩

theorem rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected.heads, rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitution.heads], fun E _ =>
    rubi04_01_09Rule032CotPowerTimesPowerOfTrinomialInCosSubstitutionCorrected_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PositiveFactor.complexWithHeads E)⟩

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (G : PowerAlgebraLaws I P) (Z : PositiveFactor I P) :
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.x rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.conditions rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.body rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.result
      rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.integrals rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 11) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (.mul (.int (-1)) (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide))) (.inv K
      (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := left_ne_zero_of_mul (A.cot_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .cot) (G :=
      I.fn .cot) (fun _ _ => rfl) "m" (by decide) hF)
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨hsin, hsin, evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalWithPowers I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), (I.fn .cot) u, hδ, (Z.pow_ne K G hz hδ),
      (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * (I.fn .cot)
      u) ((I.fn .cot) u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = (I.fn .cot) u := congrArg ((I.fn .cot)) hφ
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      (I.fn .cot) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcot : evalWithPowers I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg (I.fn .cot) hφ).trans (by simp
      [MonomialBases.monomial, hc', ht])
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.mul_power_right (m := "n") K
      vsin hn (.of_equalValues (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1)
      (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.mul_power_right (m := "n2") K
      vsin hn2 (.of_equalValues (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K
      ⟨trivial, Int.cast_one⟩ q1) (.add (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m :=
      "p") hp (by decide))) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.heads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.heads, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (Toolkit.PowerAlgebraLaws.real_with_heads E) (PositiveFactor.realWithHeads E)⟩

theorem rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.heads rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate.heads, rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitution.heads], fun E _ =>
    rubi04_01_09Rule041CotPowerTimesPowerOfTrinomialInSinSubstitutionNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PositiveFactor.complexWithHeads E)⟩

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) (G : PowerAlgebraLaws I P) (Z : PositiveFactor I P) :
    SubstitutionHoldsForAllExponents I P rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.x rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.conditions rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.body rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.result
      rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.integrals rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hn2 := eq_two_mul_even_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have hz := int_or_pos_of_conditionHolds (hc _ (List.mem_of_getElem? (i := 11) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e hδ s (.mul (Z.constantValue_pow_succ K hz hδ s (by decide) (by decide)) (.inv K (.var (m := "e") (by
      decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "n" (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "m" (by decide) hF)
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])), (P.pow (evalWithPowers I P env
      (.fn "f" (.args [.var "d", .var "e"]))) (env "m")), I.tan u, hδ, (Z.pow_ne K G hz hδ),
      (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ * I.tan u)
      (I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul
      (.var "e") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "f" (.args [.var "d", .var "e"])))⁻¹ *
      I.tan u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb,
      ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 0 1 := (congrArg I.tan hφ).trans (by simp [MonomialBases.monomial,
      hc', ht])
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul (PositiveFactor.mono Z K G hz S hT (by decide) hb) (.pow (l :=
      "p") K (.add_swap (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.add_square S K ⟨trivial,
      Int.cast_one⟩ q1) (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (.div_factor_right (.mul_power_right (m := "n") K
      vcos hn (.of_equalValues (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, Int.cast_one⟩ q1)
      (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.mul_power_right (m := "n2") K
      vcos hn2 (.of_equalValues (S.var (by decide)))) (by ring) (by ring) (by ring) (by ring) (by ring) (by
      ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.pow K (.add_square S K
      ⟨trivial, Int.cast_one⟩ q1) (.add (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m :=
      "p") hp (by decide))) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.heads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.heads, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.heads], fun E _ =>
    rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
      (Toolkit.PowerAlgebraLaws.real_with_heads E) (PositiveFactor.realWithHeads E)⟩

theorem rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.heads rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate.heads, rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitution.heads], fun E _ =>
    rubi04_01_09Rule042TanPowerTimesPowerOfTrinomialInCosSubstitutionNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
      (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PositiveFactor.complexWithHeads E)⟩

end

end OSR.Rubi
