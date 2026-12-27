module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: rules that split into two integrals -/

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.7 #34**: linearity of the numerator. -/
theorem rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.conditions rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.body rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.result rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    rcases hi with rfl | rfl <;> simp only [rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion, Defined, true_and, and_true] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun _ => by simp [rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion, Defined]
  · simp only [rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.integrals.map (·.1)) Φ "x" w)
        rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.result) = fun w => 2 * env "i" * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add hΦ.2).congr_deriv ?_
    simp [rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion, eval, Toolkit.toInt_neg_one]
    ring

theorem rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_real_integer_exponents : rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.Holds .real := rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_complex_integer_exponents : rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.Holds .complex := rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **4.7.7 #35**: linearity of the numerator. -/
theorem rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.conditions rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.body rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.result rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    rcases hi with rfl | rfl <;> simp only [rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion, Defined, true_and, and_true] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun _ => by simp [rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion, Defined]
  · simp only [rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.integrals.map (·.1)) Φ "x" w)
        rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.result) = fun w => 2 * env "i" * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add hΦ.2).congr_deriv ?_
    simp [rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion, eval, Toolkit.toInt_neg_one]
    ring

theorem rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_real_integer_exponents : rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.Holds .real := rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_complex_integer_exponents : rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.Holds .complex := rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.conditions rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.body
      rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.result rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "F" = F₀, env "c" = c, env "a" = a, env "b" = b, env "h" = h, env "i" = i₀,
      env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_real : rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.HoldsForAllExponents .real := rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_complex : rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <| rubi04_07_07Rule036ExpTimesLinearInCosOverLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.conditions rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.body
      rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.result rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "F" = F₀, env "c" = c, env "a" = a, env "b" = b, env "h" = h, env "i" = i₀,
      env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_real : rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.HoldsForAllExponents .real := rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_complex : rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <| rubi04_07_07Rule037ExpTimesLinearInSinOverLinearInCosExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi
