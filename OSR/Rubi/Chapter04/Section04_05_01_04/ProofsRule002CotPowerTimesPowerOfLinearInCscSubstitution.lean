module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution.x rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution.conditions rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution.body rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution.result
      rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution.integrals rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.csc A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have he : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    obtain ⟨jm, hm⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "d") (by decide) (by
      decide)) (.pow_int (z := 2 * jm) K (.var (m := "b") (by decide) (by decide)) h0b (.add (.var (m
      := "m") (by decide) (by decide)) (.mul (.int (-1)) (.int 1))) (by
          rw [hm]
          push_cast
          ring)))
      (mul_ne_zero h0d (zpow_ne_zero _ h0b))))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := left_ne_zero_of_mul (A.cot_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .cot) (G :=
      I.fn .cot) (fun _ _ => rfl) "m" (by decide) hF)
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_csc_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "c" + env "d" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * (I.fn .csc) u) ≠ 0 := (congrArg (fun w => env "a" + env "b" *
      (I.fn .csc) w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "n") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (by decide) hF
    refine ⟨hsin, (A.cot_eq u ▸ mul_ne_zero hcos (inv_ne_zero hsin)), (env "a" + env "b" * (I.fn
      .csc) u), (env "b"), (I.fn .csc) u, hr0, h0b, (A.csc_eq u ▸ inv_ne_zero hsin), rfl, fun N ha hb
      hc' ht hφ => ⟨0, -2 * jm, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jm : ℤ) = ((env "b") ^ (2 * jm : ℤ))⁻¹ * (env "b") ^ (0 : ℤ) from
      (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0b]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * (I.fn .csc) u) ((I.fn .csc) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .csc) u) "x" = (I.fn .csc) u :=
      (Function.update_self ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul
      (.var "d") (.var "x")))) = (I.fn .csc) u := congrArg ((I.fn .csc)) hφ
    have fx : Function.update env "x" (1 * (I.fn .csc) u) "x" = N.monomial 0 0 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht])
    have hq := (TrigPair.csc (P := P) A).square u hsin
    rw [← hc'] at hq
    have g1 : ((((-1 : ℤ) : 𝕜) * env "a") + (env "b" * (1 * (I.fn .csc) u))) = N.monomial (-1) 2 2 0 :=
      N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination -he)
      hq
    have g2 : (env "a" + (env "b" * (I.fn .csc) u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * (I.fn .csc) w))) hφ).trans g2
    have vcot : evalWithPowers I P (Function.update env "x" v) (.app1 .cot (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg (I.fn .cot) hφ).trans (by simp
      [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vcot hm (.shift_exponent (m := "n") (z := jm) K
      (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm)))) vg2
      ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, ((ConstantValue.inv K (.int 2) (by norm_num)) _ (.update (x := "x") (N
      := "I1") _)).1⟩, trivial⟩ (show (((env "m" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) * P.pow (((2 :
      ℤ) : 𝕜)) ((-1 : ℤ) : 𝕜)) + env "n") = env "n" + ((jm : ℤ) : 𝕜) from (by
          rw [hm]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, g1⟩ (.half K (.add (S.hasIntegerValue_variable (m := "m") hm
      (by decide)) (.mul (.lit (-1)) (.lit 1))) (jm) (by ring)))) (.pow K (.var fx) (.lit (-1)))) (by
      ring) (by ring) (by ring) (by ring)

theorem rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution .real :=
  rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
