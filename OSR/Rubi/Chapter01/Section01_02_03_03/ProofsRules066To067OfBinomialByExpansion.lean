module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: rules that split into two integrals -/

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.conditions rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.body rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.result rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion])
  have hn2 : env "n2" = 2 * env "n" := by simpa [Condition.Holds, Defined, eval] using heq.2.2
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, Defined, eval, hn2, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, Defined, eval, hn2, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, Defined, eval, hn2, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, Defined, eval, hn2, hkq] at h
  have k2 : I.toInt? (2 * env "n") = some (2 * kn) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, Defined, eval, hn2, hkm, hkn, hkp, hkq, k2] at hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hn2, hkm, hkn, hkp, hkq, k2]
    · exact ⟨⟨hw.1.2.1, hw.1.2.2⟩, hw.2⟩
    · exact hw
  · exact Eventually.of_forall fun _ => by simp [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, Defined]
  · simp only [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w
      simp [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    simp [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, eval, hn2, hkm, hkn, hkp, hkq, k2]
    ring

theorem rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_real_integer_exponents : rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.Holds .real := rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_complex_integer_exponents : rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.Holds .complex := rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.conditions rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.body rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.result rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion])
  have hn2 : env "n2" = 2 * env "n" := by simpa [Condition.Holds, Defined, eval] using heq.2.2
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hn2, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hn2, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hn2, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hn2, hkq] at h
  have k2 : I.toInt? (2 * env "n") = some (2 * kn) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hn2, hkm, hkn, hkp, hkq, k2] at hw
    rcases hi with rfl | rfl <;> simp [Defined, eval, hn2, hkm, hkn, hkp, hkq, k2]
    · exact ⟨⟨hw.1.2.1, hw.1.2.2⟩, hw.2⟩
    · exact hw
  · exact Eventually.of_forall fun _ => by simp [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, Defined]
  · simp only [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w
      simp [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    simp [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, eval, hn2, hkm, hkn, hkp, hkq, k2]
    ring

theorem rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_real_integer_exponents : rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.Holds .real := rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_complex_integer_exponents : rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.Holds .complex := rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.conditions rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.body
      rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.result rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "m" = m, env "d" = d, env "e" = e, env "n" = n,
      env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  subst hc
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_real : rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.HoldsForAllExponents .real := rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_complex : rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule066BinomialTimesBinomialPowerTimesTrinomialPowerExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.conditions rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.body
      rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.result rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "m" = m, env "d" = d, env "e" = e, env "n" = n,
      env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  subst hc
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_real : rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.HoldsForAllExponents .real := rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_complex : rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule067BinomialTimesTwoBinomialPowersExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi
