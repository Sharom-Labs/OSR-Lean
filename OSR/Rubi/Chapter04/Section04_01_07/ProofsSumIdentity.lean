module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRules056To076OfPowerOfBinomialInSinInUnevaluated -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.7: an identity between the integrands -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.conditions rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.body rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.result rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨M, hM⟩, -, ⟨N, hN⟩⟩ := hc
  obtain rfl : m = ((2 * M : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hM
  obtain ⟨h1, h2, h3⟩ := hF
  have c0 := L.pow.ne_zero _ _ h1
  have q : 1 + -1 * I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by linear_combination -L.fn.sq (e + f * x)
  have hM' : ((2 * M : ℤ) : 𝕜) * 2⁻¹ = (M : 𝕜) := hM
  rw [q, hM', L.pow.pow_int, L.pow.pow_int]
  refine ⟨⟨L.pow.int_defined _ M (pow_ne_zero 2 c0), h2, h3⟩, ?_⟩
  rw [zpow_mul]
  norm_cast

theorem rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting_holds_complex : rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
