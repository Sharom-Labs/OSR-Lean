module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules003To004
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.x rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.conditions rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.body rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.result
      rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.integrals rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.mul (.var (m := "b") (by decide) (by decide)) s) (.inv K (.var (m :=
      "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function_over_delta K (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), env "b", I.tan u,
      hδ, h0b, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0,
      2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) (env "b" * I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hs : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.monomial 0 1 0 1 := hT.trans (by simp
      [MonomialBases.monomial, hb, ht])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 + (env "b" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsin hm (.shift_exponent (m := "n") (z := 2 * jm) K
      (S.trig_eq_scaled_variable hT) hs ⟨trivial, trivial⟩ (show (env "m" + env "n") = env "n" + ((2 * jm : ℤ) : 𝕜) from
      (by
          rw [hm]
          push_cast
          ring))))
      (.pow K (.pow K (.add_square S K (S.square (m := "b") K (by decide)) q1) (.add (.half K
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1))) (.lit (-1)))) (by ring) (by
      ring) (by ring) (by ring)

theorem rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.heads rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.heads], fun E _ =>
    rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.heads rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution.heads], fun E _ =>
    rubi04_01_00_02Rule003SinPowerTimesTanPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.x rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.conditions rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.body rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.result
      rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.integrals rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function_over_delta K (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "n" (by decide) hF)
    refine ⟨trivial, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), env "a", I.sin u,
      hδ, h0a, hsin, rfl, fun N ha hb hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.sin u) (env "a" * I.sin u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * I.sin u := congrArg (fun w => env
      "a" * I.sin w) hφ
    have hs : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.monomial 0 1 0 1 := hT.trans (by simp
      [MonomialBases.monomial, hb, ht])
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : env "a" ^ 2 - (env "a" * I.sin u) ^ 2 = N.monomial 0 2 2 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vtan hn (.shift_exponent (m := "m") (z := 2 * jn -
      1) K (S.trig_eq_scaled_variable hT) hs ⟨trivial, trivial⟩ (show (env "m" + env "n") = env "m" + ((2 * jn - 1 : ℤ)
      : 𝕜) from (by rw [hn])))) (.pow K (.pow K (.sub_delta_sq_mul_x_sq S K (S.square (m := "a") K (by decide))
      q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.lit 1)) (jn) (by ring))) (.lit
      (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.heads rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.heads], fun E _ =>
    rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.heads rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution.heads], fun E _ =>
    rubi04_01_00_02Rule004SinPowerTimesTanPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

end OSR.Rubi
