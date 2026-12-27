module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules001To028
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.x rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.conditions rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.body rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.result
      rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.integrals rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e one_ne_zero .one (.mul (.var (m := "f") (by decide) (by decide)) (.inv K (.var (m
      := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "f") (by decide) (by decide)) h0f _, fun v hF =>
      ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, 1, env "f", I.tan u, one_ne_zero, h0f, (A.tan_eq u ▸ mul_ne_zero hsin
      (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "f" * I.tan u) (env "f" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "f" * I.tan u) "x" = env "f" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "f") (.app1 .tan (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.var "x"))))) = env "f" * I.tan u := congrArg (fun w => env
      "f" * I.tan w) hφ
    have fx : Function.update env "x" (env "f" * I.tan u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "f" ^ 2 + (env "f" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (.app2 _ (.app2
      _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var
      (by decide)) (by decide)))) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm))
      (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl ⟨trivial, trivial⟩ rfl) (by
      decide)))) (S.var (by decide)) (by decide)))) (.pow K (.var fx) (S.hasIntegerValue_variable (m := "m") hm (by
      decide)))) (.pow K (.pow K (.add_square_var K hy (S.square (m := "f") K (by decide)) q1) (.add
      (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1))) (.lit (-1)))) (by
      ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution .real :=
  rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.x rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.conditions rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.body rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.result
      rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.integrals rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e one_ne_zero .one (.mul (.mul (.int (-1)) (.var (m := "f") (by decide) (by decide)))
      (.inv K (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "f") (by decide) (by decide)) h0f _, fun v hF =>
      ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_cot_occurs A (by decide) hF
    refine ⟨hsin, hsin, 1, env "f", (I.fn .cot) u, one_ne_zero, h0f, (A.cot_eq u ▸ mul_ne_zero hcos
      (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "f" * (I.fn .cot) u) (env "f" * (I.fn .cot) u) (one_mul _)
    have hy : Function.update env "x" (env "f" * (I.fn .cot) u) "x" = env "f" * (I.fn .cot) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "f") (.app1 .cot (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.var "x"))))) = env "f" * (I.fn .cot) u := congrArg (fun w
      => env "f" * (I.fn .cot) w) hφ
    have fx : Function.update env "x" (env "f" * (I.fn .cot) u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : env "f" ^ 2 + (env "f" * (I.fn .cot) u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.cos hφ).trans (by
          rw [A.cos_eq_cot_mul_sin _ hsin]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vcos hm (.of_equalValues (.pow (.app2 _ (.app2
      _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var
      (by decide)) (by decide)))) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm))
      (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl ⟨trivial, trivial⟩ rfl) (by
      decide)))) (S.var (by decide)) (by decide)))) (.pow K (.var fx) (S.hasIntegerValue_variable (m := "m") hm (by
      decide)))) (.pow K (.pow K (.add_square_var K hy (S.square (m := "f") K (by decide)) q1) (.add
      (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1))) (.lit (-1)))) (by
      ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution .real :=
  rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.x rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.conditions rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.body rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.result
      rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.integrals rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e one_ne_zero .one (.mul (.pow_int (z := 2 * jm + 1) K (.var (m := "f") (by decide)
      (by decide)) h0f (.add (.var (m := "m") (by decide) (by decide)) (.int 1)) (by
          rw [hm]
          push_cast
          ring))
      (.inv K (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "f") (by decide) (by decide)) h0f _, fun v hF =>
      ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, 1, env "f", 1, one_ne_zero, h0f, one_ne_zero, by rw [zpow_zero, zpow_zero],
      fun N ha hb hc' ht hφ => ⟨0, 2 * jm + 2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (2 * jm + 2 : ℤ) = (env "f" ^ (2 * jm + 1 : ℤ)) * env "f" ^ (1 : ℤ) from
      (by
          rw [hb, ← zpow_add₀ h0f]
          congr 1
          ring)
      ]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "f" * I.tan u) (env "f" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "f" * I.tan u) "x" = env "f" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "f") (.app1 .tan (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.var "x"))))) = env "f" * I.tan u := congrArg (fun w => env
      "f" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "f" ^ 2 + (env "f" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vcos hm (.of_equalValues (.pow (.app2 _ (.app2 _
      (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var (by
      decide)) (by decide)))) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (.var_of_eq
      (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl ⟨trivial, trivial⟩ rfl) (by
      decide)))) (S.var (by decide)) (by decide)))) (.pow K (.pow K (.add_square_var K hy (S.square
      (m := "f") K (by decide)) q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by
      ring)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution .real :=
  rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.x rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.conditions rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.body rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.result
      rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.integrals rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e one_ne_zero .one (.mul (.mul (.int (-1)) (.pow_int (z := 2 * jm + 1) K (.var (m :=
      "f") (by decide) (by decide)) h0f (.add (.var (m := "m") (by decide) (by decide)) (.int 1)) (by
          rw [hm]
          push_cast
          ring)))
      (.inv K (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "f") (by decide) (by decide)) h0f _, fun v hF =>
      ?_⟩
    set u := env "d" + env "e" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hsin, hsin, 1, env "f", 1, one_ne_zero, h0f, one_ne_zero, by rw [zpow_zero, zpow_zero],
      fun N ha hb hc' ht hφ => ⟨0, 2 * jm + 2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (2 * jm + 2 : ℤ) = (env "f" ^ (2 * jm + 1 : ℤ)) * env "f" ^ (1 : ℤ) from
      (by
          rw [hb, ← zpow_add₀ h0f]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "f" * (I.fn .cot) u) (env "f" * (I.fn .cot) u) (one_mul _)
    have hy : Function.update env "x" (env "f" * (I.fn .cot) u) "x" = env "f" * (I.fn .cot) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "f") (.app1 .cot (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.var "x"))))) = env "f" * (I.fn .cot) u := congrArg (fun w
      => env "f" * (I.fn .cot) w) hφ
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : env "f" ^ 2 + (env "f" * (I.fn .cot) u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (.app2 _ (.app2 _
      (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var (by
      decide)) (by decide)))) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (.var_of_eq
      (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl ⟨trivial, trivial⟩ rfl) (by
      decide)))) (S.var (by decide)) (by decide)))) (.pow K (.pow K (.add_square_var K hy (S.square
      (m := "f") K (by decide)) q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by
      ring)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution .real :=
  rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
