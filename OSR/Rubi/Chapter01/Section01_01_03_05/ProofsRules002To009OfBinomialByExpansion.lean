module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: rules that split into two integrals -/

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.conditions rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.body rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.result rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, Defined, eval, hk_n, hk_p] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, hN0] at hw ⊢
    first | done | exact hw | tauto
  · simp only [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.integrals.map (·.1)) Φ "x" w) rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.result) =
        fun w => (((env "f" * (env "d")⁻¹) * Φ "I1" w) + ((((env "d" * env "e") + (((-1) * env "c") * env "f")) * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p]
    first | (field_simp; ring)

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.conditions rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.body rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.result rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy, Defined, eval, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n] at hw ⊢ <;> first | exact hw | tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hN0] at hw ⊢
    first | done | exact hw | tauto
  · simp only [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.integrals.map (·.1)) Φ "x" w) rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.result) =
        fun w => (((((env "b" * env "e") + (((-1) * env "a") * env "f")) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))⁻¹) * Φ "I1" w) + ((((-1) * ((env "d" * env "e") + (((-1) * env "c") * env "f"))) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n]
    first | (field_simp; ring)

theorem rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_real_integer_exponents : rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.Holds .real := rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_complex_integer_exponents : rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.Holds .complex := rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_real_integer_exponents : rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.Holds .real := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_complex_integer_exponents : rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.Holds .complex := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.conditions rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.body
      rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.result rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_real : rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.HoldsForAllExponents .real := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_complex : rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion.conditions rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion.body
      rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion.result rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hA := left_ne_zero_of_mul H3
  have hB := right_ne_zero_of_mul H3
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion_holds_real : rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion.HoldsForAllExponents .real := rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion_holds_complex : rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_05Rule002BinomialOverTwoBinomialsExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.conditions rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.body
      rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.result rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "e" = e, env "f" = f,
      env "c" = c, env "d" = d at *
  refine ⟨by tauto, by tauto, ?_⟩
  have hB := hF.2.2
  generalize P.pow (a + b * P.pow x n) p = V at *
  generalize P.pow x n = W at *
  field_simp
  ring

theorem rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_real : rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_complex : rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_05Rule009BinomialPowerTimesBinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi
