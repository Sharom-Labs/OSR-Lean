module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigExcluded

@[expose] public section
noncomputable section

/-! # Trigonometric-sum substitutions with only the written slope divisor -/

namespace OSR.Rubi


open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope : CalculusRule := { rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution with
  id := "integration.rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:17"
  conditions := [.int (.var "n"),
    .int (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads : List HeadSemantics := []

theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.HoldsAwayFromExcludedPointsWithPowers I P :=
  trig_substitution_holds_away_from_companion_zeros (by decide) (.tan A) (.cos A)
    A.sin_ne_zero_of_cos_eq_zero (fun _ _ => rfl) (fun _ _ h => h) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := exists_eq_two_mul_sub_of_half_sum_int K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "d") (by decide) (by decide))
      h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hcos : I.cos u ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .cos) (fun _ _ => rfl) hF
    replace hF := ((definedWithPowers_excludedExpressionsNonzero I P _ _ _).1 hF).1
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, 1, 1, I.tan u, one_ne_zero, one_ne_zero, (A.tan_eq u ▸ mul_ne_zero hsin
      (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have fx : Function.update env "x" (1 * I.tan u) "x" = N.monomial 0 0 0 1 := (Function.update_self
      ..).trans (by simp [MonomialBases.monomial, ha, hb, ht])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.pow (l := "n") K (.add
      (.const_mul_monomial (S.var (by decide)) vcos) (.div_factor_right (.const_mul_monomial (S.var (by decide)) vsin) (.var
      fx)) (by ring) (by ring) (by ring) (by ring)) hn (S.off "n" (by decide)))) (.pow K (.var fx)
      (S.hasIntegerValue_variable (m := "m") hm (by decide)))) (.pow K (.pow K (.add_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (S.hasIntegerValue_variable (m :=
      "n") hn (by decide))) (.lit 2)) (jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by
      ring) (by ring)

theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads], fun E _ =>
    rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads], fun E _ =>
    rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_instance_real :
    let r := rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "n" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope, rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hs, hc, hs.ne', hc.ne']

theorem rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_instance_complex :
    let r := rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope
    let env : String → ℂ := fun s => if s = "b" then 0 else if s = "n" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hsc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hcc : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope, rubi04_01_05Rule017SinPowerTimesPowerOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc]

def rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope : CalculusRule := { rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution with
  id := "integration.rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.5 trig^m (a cos+b sin)^n:18"
  conditions := [.int (.var "n"),
    .int (.app2 .mul (.app2 .add (.var "m") (.var "n")) (.pow (.int 2) (.int (-1)))),
    .ne (.var "d") (.int 0)] }

noncomputable def rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads : List HeadSemantics := []

theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (A : TrigAndExpLaws I) : rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.HoldsAwayFromExcludedPointsWithPowers I P :=
  trig_substitution_holds_away_from_companion_zeros (by decide) (.cot A) (.sin A)
    A.cos_ne_zero_of_sin_eq_zero (fun _ _ => rfl) (fun _ _ h => h) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun
      _ => (I.toInt?_eq _ _).1
    obtain ⟨jm, hm⟩ := exists_eq_two_mul_sub_of_half_sum_int K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.apply_linear_ne_zero_of_excludedExpressionsNonzero (o₂ := .sin) (fun _ _ => rfl) hF
    replace hF := ((definedWithPowers_excludedExpressionsNonzero I P _ _ _).1 hF).1
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hsin, hsin, 1, 1, (I.fn .cot) u, one_ne_zero, one_ne_zero, (A.cot_eq u ▸ mul_ne_zero
      hcos (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * (I.fn .cot) u) ((I.fn .cot) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .cot) u) "x" = (I.fn .cot) u :=
      (Function.update_self ..).trans (one_mul _)
    have fx : Function.update env "x" (1 * (I.fn .cot) u) "x" = N.monomial 0 0 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : 1 + (I.fn .cot) u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.cos hφ).trans (by
          rw [A.cos_eq_cot_mul_sin _ hsin]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vcos hm (.pow (l := "n") K (.add_rev
      (.div_factor_right (.const_mul_monomial (S.var (by decide)) vcos) (.var fx)) (.const_mul_monomial (S.var (by decide))
      vsin) (by ring) (by ring) (by ring) (by ring)) hn (S.off "n" (by decide)))) (.pow K (.var fx)
      (S.hasIntegerValue_variable (m := "m") hm (by decide)))) (.pow K (.pow K (.add_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (.add (S.hasIntegerValue_variable (m := "m") hm (by decide)) (S.hasIntegerValue_variable (m :=
      "n") hn (by decide))) (.lit 2)) (jm + 1) (by ring))) (.lit (-1)))) (by ring) (by ring) (by
      ring) (by ring)

theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads], fun E _ =>
    rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope.heads], fun E _ =>
    rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_instance_real :
    let r := rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope
    let env : String → ℝ := fun s => if s = "a" then 0 else if s = "n" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope, rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, hs, hc, hs.ne', hc.ne']

theorem rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope_instance_complex :
    let r := rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope
    let env : String → ℂ := fun s => if s = "a" then 0 else if s = "n" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hsc : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact hs
  have hcc : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitutionWithWrittenSlope, rubi04_01_05Rule018CosPowerTimesPowerOfLinearInCosAndSinSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hsc, hcc, Complex.slitPlane_ne_zero hsc, Complex.slitPlane_ne_zero hcc]

end OSR.Rubi
