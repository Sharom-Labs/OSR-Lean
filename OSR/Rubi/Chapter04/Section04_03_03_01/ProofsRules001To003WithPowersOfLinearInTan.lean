module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12682
  description := "RUBI 4.3.3.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):2" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate_holds_real_integer_exponents : rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.conditions rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.body
    rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.result rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Real.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.result) = fun w => env "B" * env "d" * (env "b")⁻¹ * Φ "I1" w +
            (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Real.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate_holds_complex_integer_exponents : rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.conditions rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.body
    rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.result rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Complex.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
      try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · simp only [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate.result) = fun w => env "B" * env "d" * (env "b")⁻¹ * Φ "I1" w +
            (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Complex.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution.x rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution.conditions rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution.body rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution.result
      rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution.integrals rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have he1 : env "b" * env "c" + env "a" * env "d" = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have he3 : env "b" * env "d" = env "a" * env "c" := mul_left_cancel₀ h0a <| by
      linear_combination env "b" * he1 - env "c" * he
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.mul (.var (m := "a") (by decide) (by decide)) (.var (m :=
      "c") (by decide) (by decide))) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (env "a" * env "c"), 1, hr0, (mul_ne_zero
      h0a h0c), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "a" + (env "b" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg1 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g1
    have g3 : (env "c" + (env "d" * I.tan u)) = N.monomial (-1) 1 (-2) 0 := N.mon_of_mul ha (by
          rw [hb]
          simp only [zpow_ofNat]
          linear_combination I.tan u * he1 + I.tan u ^ 2 * he3)
      hq
    have vg3 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "c") (.app2 .mul (.var "d")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "c" + (env "d" * I.tan w))) hφ).trans g3
    exact MonomialQuotientValue.congr (.mul (.mul (.shift_exponent (m := "m") (z := -1) K (.app2 _ (S.var (by decide)) (.app2
      _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm)))) vg1 ⟨trivial, ⟨trivial, trivial⟩⟩ (show
      (env "m" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring)))
      (.shift_exponent (m := "n") (z := -1) K (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide))
      (.expression_to_variable (hT.trans hy.symm)))) vg3 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "n" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "n" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring))))
      (.of_equalValues (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans
      hy.symm)))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction.conditions rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction.body rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction.result rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "A" = A, env "B" = B at *
  obtain ⟨H1, Ho1, hq1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a ^ 2 * f * m ≠ 0 := by
    rw [show 2 * a ^ 2 * f * m = 2 * f * m * a ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H10, hp2.1⟩, H10⟩, ⟨⟨⟨⟨H10, H8⟩, hn2⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H2))
      (H3)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m *
      (A * a ^ 2 * d - A * a * b * c - A * b ^ 2 * d * I.tan (e + f * x) ^ 2 - A * b ^ 2 * d + B *
      a ^ 2 * c + 2 * B * a ^ 2 * d * I.tan (e + f * x) + 2 * B * a * b * d * I.tan
      (e + f * x) ^ 2 + B * a * b * d)) / (2 * b * a ^ 2 * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction_holds_complex : rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_03_01Rule003PowerOfLinearInTanTimesTwoFactorsOfLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansion_holds_complex_integer_exponents : rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate) rfl []
    (by simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansion, rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate]) (by simp)
    rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansion_holds_real_integer_exponents : rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate) rfl []
    (by simp [rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansion, rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate]) (by simp)
    rubi04_03_03_01Rule002TwoFactorsOfLinearInTanOverLinearInTanExpansionNondegenerate_holds_real_integer_exponents
