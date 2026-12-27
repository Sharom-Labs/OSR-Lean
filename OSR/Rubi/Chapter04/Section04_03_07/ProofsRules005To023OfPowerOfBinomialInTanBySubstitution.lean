module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_07.StatedRules002To023
public import OSR.Toolkit.SubstitutionRule
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.FreeFactor
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_07Rule005PowerOfBinomialInTanSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) (T : TrigStrictDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.conditions rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.body
      rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.result rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.integrals rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF =>
    ⟨env "c" * I.ext.fn "ff" [env "e", env "f"] * (env "f")⁻¹,
      env "c" * (env "f" * (1 + I.tan (env "e" + env "f" * t) ^ 2)) * (I.ext.fn "ff" [env "e", env "f"])⁻¹, ?_⟩
  obtain ⟨hd, hc, h, hf⟩ : (I.ext.fnDefined "ff" [env "e", env "f"] ∧ I.ext.fn "ff" [env "e", env "f"] ≠ 0 ∧ env "c" ≠ 0 ∧
      env "f" ≠ 0) := by
    have h1 := hcs (.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)) (by simp [rubi04_03_07Rule005PowerOfBinomialInTanSubstitution])
    have h2 := hcs (.ne (.var "c") (.int 0)) (by simp [rubi04_03_07Rule005PowerOfBinomialInTanSubstitution])
    have h3 := hcs (.ne (.var "f") (.int 0)) (by simp [rubi04_03_07Rule005PowerOfBinomialInTanSubstitution])
    simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  clear hcs
  simp [rubi04_03_07Rule005PowerOfBinomialInTanSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
    substitutedValueAtWithPowers, K.pow_neg_one, K.pow_ofNat] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f,
    env "p" = p, env "c" = c, env "n" = n at *
  generalize I.ext.fn "ff" [e, f] = d at *
  obtain ⟨⟨ht, hn⟩, hp⟩ := hF
  have h1 : ∀ v, d * (c * I.tan (e + f * v) * d⁻¹) = c * I.tan (e + f * v) :=
    fun v => by field_simp
  have h2 : ∀ v, c ^ 2 + d ^ 2 * (c * I.tan (e + f * v) * d⁻¹) ^ 2 =
      c ^ 2 * (1 + I.tan (e + f * v) ^ 2) := fun v => by field_simp
  have h3 := A.one_add_tan_sq_ne_zero ht.self_of_nhds
  simp only [h1, h2]
  refine ⟨⟨ht, hd, .inl hc⟩, ((T.hasStrictDerivAt_tan_linear A ht.self_of_nhds).const_mul c).mul_const _,
    ⟨⟨h, hf, h3⟩, hc⟩, ⟨⟨⟨hd, hn⟩, hp⟩, hd, ?_⟩, ?_, hd, .inl hf⟩
  · filter_upwards [ht] with v h4
    exact .inl (mul_ne_zero (pow_ne_zero 2 h) (A.one_add_tan_sq_ne_zero h4))
  · field_simp

theorem rubi04_03_07Rule005PowerOfBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule005PowerOfBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.heads], fun E _ => rubi04_03_07Rule005PowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule005PowerOfBinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule005PowerOfBinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule005PowerOfBinomialInTanSubstitution.heads], fun E _ => rubi04_03_07Rule005PowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)⟩

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.x rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.conditions rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.body rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.result
      rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.integrals rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.mul (.var (m := "c") (by decide) (by decide)) (.pow_int (z := 2 * jm +
      1) K s hδ (.add (.var (m := "m") (by decide) (by decide)) (.int 1)) (by
          rw [hm]
          push_cast
          ring)))
      (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function_over_delta K (.var (m := "c") (by decide) (by decide)) h0c _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), env "c", I.tan u,
      hδ, h0c, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨2 *
      jm, 2, ?_, ?_⟩⟩
    · rw [show N.a ^ (2 * jm : ℤ) = (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^ (2 *
      jm + 1 : ℤ)) * evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^ (-1 : ℤ) from (by
          rw [ha, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "c" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) (env "c" * I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "c" * I.tan u := congrArg (fun w => env
      "c" * I.tan w) hφ
    have fx : Function.update env "x" (env "c" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var
      "f"])))⁻¹ * I.tan u) "x" = N.monomial (-1) 1 0 1 := (Function.update_self ..).trans (by simp
      [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "c" ^ 2 + (env "c" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.trig_eq_scaled_variable hT) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))) (.pow K (.var fx) (S.hasIntegerValue_variable (m := "m") hm (by decide))))
      (.pow K (.pow K (.add_square S K (S.square (m := "c") K (by decide)) q1) (.add (.half K
      (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1))) (.lit (-1)))) (by ring) (by
      ring) (by ring) (by ring)

theorem rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule007SinPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.x rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.conditions rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.body rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.result
      rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.integrals rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by decide))
      (.pow_int (z := 2 * jm + 1) K s hδ (.var (m := "m") (by decide) (by decide)) hm)) (mul_ne_zero
      h0f (zpow_ne_zero _ hδ))))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), evalWithPowers I P env (.fn "ff"
      (.args [.var "e", .var "f"])), 1, (I.fn .sec) u, hδ, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero
      hcos), rfl, fun N ha hb hc' ht hφ => ⟨-2 * jm - 2, 0, ?_, ?_⟩⟩
    · rw [show N.a ^ (-2 * jm - 2 : ℤ) = (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^
      (2 * jm + 1 : ℤ))⁻¹ * evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^ (-1 : ℤ) from (by
          rw [ha, ← zpow_neg, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec)
      u) ((I.fn .sec) u) (by field_simp)
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      (I.fn .sec) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have hq2 := ((TrigPair.sec (P := P) A).square u hcos).trans (zpow_ofNat _ 2)
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 (-1) := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, A.sec_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (.of_value
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, (definedWithPowers_square (s _ (.update _)).1)⟩,
      (definedWithPowers_square trivial)⟩⟩ (.trans (show ((env "a" + (((-1 : ℤ) : 𝕜) * env "b")) + ((env "b" *
      P.pow (evalWithPowers I P (Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var
      "f"])))⁻¹ * (I.fn .sec) u)) (.fn "ff" (.args [.var "e", .var "f"]))) ((2 : ℤ) : 𝕜)) * P.pow
      (((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec) u)) ((2 : ℤ) : 𝕜))) =
      (env "a" + (env "b" * P.pow (I.tan u) ((2 : ℤ) : 𝕜))) from (by
          rw [S.scale.2]
          push_cast
          rw [K.pow_two, K.pow_two, K.pow_two, mul_pow, inv_pow, mul_assoc, mul_inv_cancel_left₀
            (pow_ne_zero 2 hδ)]
          linear_combination env "b" * hq2))
      (congrArg (fun w => (env "a" + (env "b" * P.pow (I.tan w) ((2 : ℤ) : 𝕜)))) hφ).symm)) (S.var
      (by decide)) (by decide)))) (.pow K (.add_square S K ⟨trivial, by simp only [evalWithPowers,
      Int.cast_neg, Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.mul
      (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.pow K (.var fx) (.add (S.hasIntegerValue_variable (m := "m")
      hm (by decide)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.heads rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.heads rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule008SinPowerTimesPowerOfQuadraticBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.x rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.conditions rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.body rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.result
      rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.integrals rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 2) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by decide))
      (.pow_int (z := 2 * jm + 1) K s hδ (.var (m := "m") (by decide) (by decide)) hm)) (mul_ne_zero
      h0f (zpow_ne_zero _ hδ))))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), evalWithPowers I P env (.fn "ff"
      (.args [.var "e", .var "f"])), 1, (I.fn .sec) u, hδ, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero
      hcos), rfl, fun N ha hb hc' ht hφ => ⟨-2 * jm - 2, 0, ?_, ?_⟩⟩
    · rw [show N.a ^ (-2 * jm - 2 : ℤ) = (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^
      (2 * jm + 1 : ℤ))⁻¹ * evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])) ^ (-1 : ℤ) from (by
          rw [ha, ← zpow_neg, ← zpow_add₀ hδ]
          congr 1
          ring)
      , hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * (I.fn .sec)
      u) ((I.fn .sec) u) (by field_simp)
    have fx : Function.update env "x" ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      (I.fn .sec) u) "x" = N.monomial (-1) 0 0 1 := (Function.update_self ..).trans (by simp [MonomialBases.monomial,
      ha, hb, ht, mul_comm])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.tan hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 (-1) := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, A.sec_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (MonomialQuotientValue.equalValues
      (.add (.of_equalValues (S.var (by decide))) (.div_factor_right (.mul_power_right (m := "n") K vtan hn (.of_equalValues
      (S.var (by decide)))) (.pow K (.add_square S K ⟨trivial, by simp only [evalWithPowers, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (by ring)
      (by ring) (by ring) (by ring)) (by ring) (by ring) (by ring) (by ring)) (S.var (by decide)) (by
      decide)))) (.pow K (.add_square S K ⟨trivial, by simp only [evalWithPowers, Int.cast_neg, Int.cast_one]⟩
      q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by
      ring)))) (.pow K (.pow K (.var fx) (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.lit 1))) (.lit
      (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule009SinPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.x rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.conditions rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.body rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.result
      rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.integrals rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 10) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 4) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul (.mul (.var (m := "c") (by decide) (by decide)) s) (.inv K (.var (m :=
      "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function_over_delta K (.var (m := "c") (by decide) (by decide)) h0c _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), env "c", 1, hδ, h0c,
      one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "c" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) (env "c" * I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "c" * I.tan u := congrArg (fun w => env
      "c" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "c" ^ 2 + (env "c" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    exact MonomialQuotientValue.congr (.div_factor_right (.of_equalValues (.app2 _ (.pow (.of_value ⟨⟨⟨trivial, (s _ (.update _)).1⟩,
      trivial⟩, ((ConstantValue.inv K (.var (m := "c") (by decide) (by decide)) h0c) _ (.update (x := "x") (N
      := "I1") _)).1⟩ (.trans (show (((env "d" * evalWithPowers I P (Function.update env "x" (env "c" * (evalWithPowers
      I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.tan u)) (.fn "ff" (.args [.var "e", .var
      "f"]))) * (env "c" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.tan u)) *
      P.pow (env "c") ((-1 : ℤ) : 𝕜)) = (env "d" * I.tan u) from (by
          rw [S.scale.2]
          push_cast
          rw [K.pow_neg_one]
          field_simp))
      (congrArg (fun w => (env "d" * I.tan w)) hφ).symm)) (S.var (by decide)) (by decide)) (.pow
      (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (S.trig_eq_scaled_variable hT) (S.var (by decide))
      (by decide)))) (S.var (by decide)) (by decide)))) (.pow K (.add_square S K (S.square (m := "c")
      K (by decide)) q1) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule014TanPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.x rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.conditions rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.body rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.result
      rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.integrals rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 10) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 14) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 11) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 9) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 9) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.mul (.pow_int (z := 2 * jm - 1) K (.var (m := "c") (by
      decide) (by decide)) h0c (.add (.var (m := "m") (by decide) (by decide)) (.mul (.int (-1))
      (.int 1))) (by
          rw [hm]
          push_cast
          ring))
      (.var (m := "f") (by decide) (by decide))) (mul_ne_zero (zpow_ne_zero _ h0c) h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function_over_delta K (.var (m := "c") (by decide) (by decide)) h0c _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hcos, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), env "c", 1, hδ, h0c,
      one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jm + 2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jm + 2 : ℤ) = (env "c" ^ (2 * jm - 1 : ℤ))⁻¹ * env "c" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0c]
          congr 1
          ring)
      ]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "c" * (evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ *
      I.tan u) (env "c" * I.tan u) (by field_simp)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "c") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "c" * I.tan u := congrArg (fun w => env
      "c" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "c" ^ 2 + (env "c" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_left (.mul_power_left (m := "m") K vsec hm (.of_equalValues (.pow (.app2 _ (S.var (by
      decide)) (.app2 _ (S.var (by decide)) (.pow (S.trig_eq_scaled_variable hT) (S.var (by decide)) (by decide))))
      (S.var (by decide)) (by decide)))) (.pow K (.add_square S K (S.square (m := "c") K (by decide))
      q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.mul (.lit (-1))
      (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule019SecPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.x rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.conditions rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.body rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.result
      rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.integrals rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    obtain ⟨jp, hp⟩ : ∃ j : ℤ, env "p" = j := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "n" (by decide) hF)
    refine ⟨trivial, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.sin u, hδ,
      one_ne_zero, hsin, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have fs : I.sin u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsec hm (.pow (l := "p") K (.add_rev (.div_factor_right
      (.of_equalValues (S.var (by decide))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K
      (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.div_factor_right (.mul_power_right (m := "n") K
      vtan hn (.of_equalValues (S.var (by decide)))) (.pow K (.scaled S fs) (S.hasIntegerValue_variable (m := "n") hn (by
      decide)))) (by ring) (by ring) (by ring) (by ring)) hp (S.off "p" (by decide)))) (.pow K (.pow
      K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (.add (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (.mul (S.hasIntegerValue_variable (m := "n") hn (by decide)) (S.hasIntegerValue_variable (m := "p") hp (by
      decide)))) (.lit 1)) (jn * jp + jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring)
      (by ring)

theorem rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.x rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.conditions rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.body rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.result
      rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.integrals rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have s := ConstantValue.function_of_two_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 3) rfl)).1 ⟨by
      decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f hδ s (.mul s (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_over_delta K _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "n" (by decide) hF)
    refine ⟨trivial, hcos, evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])), 1, I.sin u, hδ,
      one_ne_zero, hsin, rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v ((evalWithPowers I P env (.fn "ff" (.args [.var "e", .var "f"])))⁻¹ * I.sin u)
      (I.sin u) (by field_simp)
    have fs : I.sin u = N.monomial 0 0 0 1 := by simp [MonomialBases.monomial, hb, ht]
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.sin u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_left (.mul_power_left (m := "m") K vsec hm (.of_equalValues (.pow (MonomialQuotientValue.equalValues (.div_factor_right
      (.add_rev (.div_factor_right (.of_equalValues (S.var (by decide))) (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial,
      Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide)) (jn) (by ring)))) (.div_factor_right
      (.mul_power_right (m := "n") K vtan hn (.of_equalValues (S.var (by decide)))) (.pow K (.scaled S fs)
      (S.hasIntegerValue_variable (m := "n") hn (by decide)))) (by ring) (by ring) (by ring) (by ring)) (.pow K (.pow
      K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K (S.hasIntegerValue_variable (m := "n") hn (by decide))
      (jn) (by ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)) (S.var (by decide)) (by
      decide)))) (.mul .one (.pow K (.pow K (.sub_delta_sq_mul_x_sq S K ⟨trivial, Int.cast_one⟩ q1) (.half K
      (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (.lit 1)) (jm + 1) (by ring))) (.lit (-1))))) (by
      ring) (by ring) (by ring) (by ring)

theorem rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.heads rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution.heads], fun E _ =>
    rubi04_03_07Rule021SecPowerTimesPowerOfBinomialInTanSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

end

/-! Substitutions with a free factor `ff[e, f]` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution.heads rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution.heads], fun E _ =>
    substitutionHoldsForAllExponents_of_abstracted_expression (z := "z") (by decide)
      (.args (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (List.mem_of_getElem? (i := 1) rfl)
      (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, AbstractableCondition, SubtermCanBeAbstracted, Expr.args]) (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, SubtermCanBeAbstracted])
      (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, SubtermCanBeAbstracted]) (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, SubtermCanBeAbstracted])
      (real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
      have hz₀ : env "z" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "z") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
        rfl))
      have hd₀ : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      refine ⟨fun σ => env "z" * (env "d" * σ) ^ env "m" * (env "f")⁻¹, fun v => Real.sin (env "e" +
        env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹ * (env "z")⁻¹, fun v hF => ?_⟩
      dsimp only [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitution, abstractFunctionVariables, TrigSubstitutionPoint] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff,
        RealRule.definedWithPowers_real_binary_iff, RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff,
        RealRule.definedWithPowers_real_sqrt_iff, RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers,
        RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := by
        (try casesm* _ ∧ _)
        assumption
      have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
      have hD := (RealRule.hasStrictDerivAt_tan_line hc).mul_const (env "z")⁻¹
      have hW : 0 < (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by positivity
      have hD₀ : (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ * env "f" * (env "z")⁻¹ ≠ 0 := mul_ne_zero
        (mul_ne_zero hW.ne' hf₀) (inv_ne_zero hz₀)
      have z₁ : ∀ q : ℝ, q * env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 2 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 2 := fun q => by field_simp
      have z₃ : env "z" ^ 2 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" *
        v))⁻¹ * (env "z")⁻¹) ^ 2 = (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f"
        * v))⁻¹) ^ 2 := by field_simp
      have z₄ : ∀ q : ℝ, q * env "z" ^ 4 * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" +
        env "f" * v))⁻¹ * (env "z")⁻¹) ^ 4 = q * (Real.sin (env "e" + env "f" * v) * (Real.cos (env
        "e" + env "f" * v))⁻¹) ^ 4 := fun q => by field_simp
      have z₂ : 1 + (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env "f" * v))⁻¹) ^ 2 =
        (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ := by
        field_simp
        linarith
      obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
      have hd : 0 < env "d" * (Real.cos (env "e" + env "f" * v))⁻¹ ∨ env "d" * (Real.cos (env "e" +
        env "f" * v))⁻¹ ≠ 0 ∧ ∃ k : ℤ, env "m" = k := by
        casesm* _ ∧ _
        assumption
      have hd₁ := RealRule.div_rpow_eq_mul_sign_rpow_mul hd₀ hc s₁ s₂ s₃ hd
      have k₂ := Real.rpow_pos_of_pos hW (env "m" * 2⁻¹)
      rw [s₀, z₁, z₃, z₂]
      refine ⟨hc, ⟨hc, hz₀⟩, fun E hE hx => ?_, by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), _, hD, hD₀,
                ?_⟩
      · rw [hx, hE "z" (by decide) (by decide), hE "d" (by decide) (by decide), hE "e" (by decide)
        (by decide), hE "f" (by decide) (by decide), hE "m" (by decide) (by decide), inv_pow, hd₁]
        refine ⟨by
          (try casesm* _ ∧ _)
          constructorm* _ ∧ _ <;>
            first | assumption | exact .inl (by assumption) | exact .inl (by positivity) |
              exact le_of_lt (by assumption) | positivity | (change _ ≠ _; positivity), ?_⟩
        generalize (env "d" * σ) ^ env "m" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (env "m" * 2⁻¹) = K at *
        field_simp
      · rw [hd₁, Real.rpow_add hW, Real.rpow_neg_one]
        generalize (env "d" * σ) ^ env "m" = Q at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ ^ (env "m" * 2⁻¹) = K at *
        generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * v) * (Real.cos (env "e" + env
          "f" * v))⁻¹) ^ 2) ^ env "p" = T at *
        generalize (Real.cos (env "e" + env "f" * v) ^ 2)⁻¹ = W at *
        field_simp)⟩

end

end OSR.Rubi
