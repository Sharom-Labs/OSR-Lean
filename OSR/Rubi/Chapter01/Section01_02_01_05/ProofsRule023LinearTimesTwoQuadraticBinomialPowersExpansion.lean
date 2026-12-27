module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To027WithPowersOfQuadratic
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: rules that split into two integrals -/

namespace OSR.Rubi
section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Linearity: `(g + h x)(…) = g (…) + h x (…)`. -/
theorem rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.conditions rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.body rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.result
      rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp only [rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion, Defined] at hw ⊢
      exact ⟨hw.1.2, hw.2⟩
    · filter_upwards [hF] with w hw
      simp only [rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion, Defined] at hw ⊢
      exact ⟨⟨trivial, hw.1.2⟩, hw.2⟩
  · exact Eventually.of_forall fun _ => by simp [rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion, Defined]
  · simp only [rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.result) = fun w => env "g" * Φ "I1" w + env "h" * Φ "I2" w := by
      funext w
      simp [rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion, eval]
    ring

theorem rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_real_integer_exponents : rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.Holds .real := rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_complex_integer_exponents : rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.Holds .complex :=
  rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.conditions rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.body
      rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.result rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "c" = c, env "p" = p, env "d" = d,
      env "f" = f, env "q" = q at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_real : rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_complex : rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_05Rule023LinearTimesTwoQuadraticBinomialPowersExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi
