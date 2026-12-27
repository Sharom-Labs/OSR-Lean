module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Reciprocal trigonometric substitutions with parity and slope -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The change of variable retains its parity and its nonzero slope. -/
def rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope : CalculusRule := { rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution with
  id := "integration.rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:3"
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1)))), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope_with_scale {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.x ((.ne (.var "a") (.int 0)) :: rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.conditions) rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.body rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.result
      rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.integrals rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.csc A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "f") (by decide) (by
      decide)) (.pow_int (z := 2 * jn - 1) K (.var (m := "a") (by decide) (by decide)) h0a (.var (m
      := "n") (by decide) (by decide)) hn)) (mul_ne_zero h0f (zpow_ne_zero _ h0a))))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hsin, (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), 1, env "a", (I.fn .csc) u,
      one_ne_zero, h0a, (A.csc_eq u ▸ inv_ne_zero hsin), rfl, fun N ha hb hc' ht hφ => ⟨0, -2 * jn +
      2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jn + 2 : ℤ) = (env "a" ^ (2 * jn - 1 : ℤ))⁻¹ * env "a" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * (I.fn .csc) u) (env "a" * (I.fn .csc) u) (one_mul _)
    have hy : Function.update env "x" (env "a" * (I.fn .csc) u) "x" = env "a" * (I.fn .csc) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .csc (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * (I.fn .csc) u := congrArg (fun w
      => env "a" * (I.fn .csc) w) hφ
    have hs : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .csc (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.monomial 0 1 0 1 := hT.trans (by simp
      [MonomialBases.monomial, hb, ht])
    have hq := (TrigPair.csc (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : (-1) + (env "a" * (I.fn .csc) u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq, A.cos_eq_cot_mul_sin _ hsin]
          simp [MonomialBases.monomial, hc', ht, A.csc_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vsec hn (.shift_exponent (m := "m") (z := 2 * jn -
      2) K (.expression_to_variable (hT.trans hy.symm)) hs ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (show ((env "m" +
      env "n") + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((2 * jn - 2 : ℤ) : 𝕜) from (by
          rw [hn]
          push_cast
          ring))))
      (.pow K (.pow K (.add_square_div K hy h0a ⟨trivial, by simp only [evalWithPowers, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.lit 1)) (jn) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.x rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.conditions rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.body rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.result
      rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.integrals rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope.substs := by
  intro env hc t hF
  have ha0 := K.base_ne_zero_of_pow_defined (m := "m")
    (e := .app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
    (by decide) hF.self_of_nhds
  have ha : env "a" ≠ 0 := by
    intro hz
    simp [rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope, rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitution, evalWithPowers, Function.update_of_ne, hz] at ha0
  refine rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope_with_scale K A env (fun c hm => ?_) t hF
  rcases List.mem_cons.1 hm with rfl | hm
  · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha
  · exact hc c hm

theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope .real :=
  rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_03Rule003CscPowerTimesSecPowerSubstitutionWithParityAndSlope_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- The change of variable retains its parity and its nonzero slope. -/
def rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope : CalculusRule := { rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution with
  id := "integration.rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:4"
  conditions := [.int (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.int 2) (.int (-1)))), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope_with_scale {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.x ((.ne (.var "a") (.int 0)) :: rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.conditions) rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.body rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.result
      rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.integrals rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
    obtain ⟨jn, hn⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "n") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.var (m := "f") (by decide) (by
      decide)) (.pow_int (z := 2 * jn - 1) K (.var (m := "a") (by decide) (by decide)) h0a (.var (m
      := "n") (by decide) (by decide)) hn)) (mul_ne_zero h0f (zpow_ne_zero _ h0a))))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), 1, env "a", (I.fn .sec) u,
      one_ne_zero, h0a, (A.sec_eq u ▸ inv_ne_zero hcos), rfl, fun N ha hb hc' ht hφ => ⟨0, -2 * jn +
      2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jn + 2 : ℤ) = (env "a" ^ (2 * jn - 1 : ℤ))⁻¹ * env "a" ^ (1 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * (I.fn .sec) u) (env "a" * (I.fn .sec) u) (one_mul _)
    have hy : Function.update env "x" (env "a" * (I.fn .sec) u) "x" = env "a" * (I.fn .sec) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * (I.fn .sec) u := congrArg (fun w
      => env "a" * (I.fn .sec) w) hφ
    have hs : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = N.monomial 0 1 0 1 := hT.trans (by simp
      [MonomialBases.monomial, hb, ht])
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (env "a" * (I.fn .sec) u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcsc : evalWithPowers I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg (I.fn .csc) hφ).trans (by
          rw [A.csc_eq, A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, A.sec_eq, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vcsc hn (.shift_exponent (m := "m") (z := 2 * jn -
      2) K (.expression_to_variable (hT.trans hy.symm)) hs ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ (show ((env "m" +
      env "n") + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((2 * jn - 2 : ℤ) : 𝕜) from (by
          rw [hn]
          push_cast
          ring))))
      (.pow K (.pow K (.add_square_div K hy h0a ⟨trivial, by simp only [evalWithPowers, Int.cast_neg,
      Int.cast_one]⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.lit 1)) (jn) (by
      ring))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.x rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.conditions rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.body rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.result
      rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.integrals rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope.substs := by
  intro env hc t hF
  have ha0 := K.base_ne_zero_of_pow_defined (m := "m")
    (e := .app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
    (by decide) hF.self_of_nhds
  have ha : env "a" ≠ 0 := by
    intro hz
    simp [rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope, rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitution, evalWithPowers, Function.update_of_ne, hz] at ha0
  refine rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope_with_scale K A env (fun c hm => ?_) t hF
  rcases List.mem_cons.1 hm with rfl | hm
  · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha
  · exact hc c hm

theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope .real :=
  rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_03Rule004SecPowerTimesCscPowerSubstitutionWithParityAndSlope_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
