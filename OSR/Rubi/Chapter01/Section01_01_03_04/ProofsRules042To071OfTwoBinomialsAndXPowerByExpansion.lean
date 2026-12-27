module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: rules that split into two integrals -/

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.conditions rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.body
      rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.result rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.integrals := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
    (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion])
  have hKv : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by simpa [eval] using hK.2.2
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion, Defined, eval, hkn] at h
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.body →
      (m < 0 → env "e" ≠ 0 ∧ w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧ env "a" + env "b" * w ^ n ≠ 0 ∧
        env "c" + env "d" * w ^ n ≠ 0 := by
    intro w h
    simp [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion, Defined, eval, hkm, hkn, Toolkit.toInt_neg_one] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3, h4⟩ := hD w hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hkm, hkn, Toolkit.toInt_neg_one]
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, h4⟩
  · exact Eventually.of_forall fun _ => by
      simp [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hKv]
  · simp only [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.result) = fun w =>
          env "b" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I1" w +
            -env "d" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    obtain ⟨-, -, h3, h4⟩ := hD t hF.self_of_nhds
    simp [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion, eval, hkm, hkn, Toolkit.toInt_neg_one]
    field_simp
    ring

theorem rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_real_integer_exponents : rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.Holds .real := rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_complex_integer_exponents : rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.Holds .complex :=
  rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.conditions rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.body
      rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.result rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_real : rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.HoldsForAllExponents .real := rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_complex : rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_04Rule042XPowerOverTwoBinomialsExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.conditions rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.body
      rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.result rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.integrals := by
  intro env hc t hF
  have hK := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion])
  simp [Condition.Holds, Defined, eval] at hK
  rcases hm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, Defined, eval, hn] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, Defined, eval, Toolkit.toInt_neg_one, hm, hn] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hK]
  · simp only [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, Defined, eval, Toolkit.toInt_neg_one, hm, hn] at ht
    have hA : ¬ env "a" + env "b" * t ^ n = 0 := by tauto
    have hB : ¬ env "c" + env "d" * t ^ n = 0 := by tauto
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.result) = fun w =>
          env "b" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I1" w +
            -1 * env "d" * (env "b" * env "c" + -1 * env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, eval, Toolkit.toInt_neg_one, hm, hn]
    field_simp
    ring

theorem rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_real_integer_exponents : rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.Holds .real := rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_complex_integer_exponents : rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.Holds .complex := rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.conditions rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.body
      rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.result rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_real : rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.HoldsForAllExponents .real := rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_complex : rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_04Rule071XPowerOverTwoBinomialsExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi
