module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules011To052
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.7: rules that split into two integrals -/

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.conditions rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.body rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.result rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion, Defined, eval] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w; simp [rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion, eval]
    ring

theorem rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_real_integer_exponents : rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.Holds .real := rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_complex_integer_exponents : rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.Holds .complex := rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.conditions rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.body
      rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.result rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "A" = A, env "B" = B, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "p" = p at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_real : rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.HoldsForAllExponents .real := rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_complex : rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_07Rule044BinomialTimesBinomialPowerExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.conditions rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.body rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.result rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.integrals := by
  intro env hc t hF
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hkp] at h
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hkq] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, Defined, eval, hkm, hkn, hkp, hkq] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, Defined, assignmentWithIntegralValues]
  · simp only [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.result) = fun w => env "A" * Φ "I1" w + env "B" * Φ "I2" w := by
      funext w; simp [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, eval]
    ring

theorem rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_real_integer_exponents : rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.Holds .real := rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_complex_integer_exponents : rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.Holds .complex := rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.conditions rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.body
      rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.result rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "A" = A, env "B" = B, env "m" = m, env "a" = a, env "b" = b, env "n" = n,
      env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_real : rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.HoldsForAllExponents .real := rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_complex : rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_07Rule052BinomialTimesTwoBinomialPowersExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi
