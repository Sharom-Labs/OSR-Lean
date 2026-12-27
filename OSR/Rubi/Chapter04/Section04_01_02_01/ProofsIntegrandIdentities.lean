module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule026SinSquaredTimesPowerOfLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule029TwoPowersOfLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule050TwoPowersOfLinearInSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules030To031OfTwoPowersOfLinearInSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules032To035WithPowersOfLinearInSinByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules036To038WithPowersOfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules039To043OfSqrtOfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules044To045OfSqrtOfLinearInSin -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules046To049WithPowersOfLinearInSin -- shake: keep (proof discovery)

@[expose] public section

/-! # Rubi section 4.1.2.1: integrands rewritten by an identity -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.body rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion, Toolkit.productExpression, Toolkit.sumExpression, powerExpression, rootExpression, variableExpression, integerExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, h0⟩ := hF
  obtain ⟨S0, D0⟩ := mul_ne_zero_iff.1 h0
  have hS := L.root_sq _ hr
  generalize I.root (a + b * I.sin (e + f * x)) 2 = S at *
  generalize I.sin (e + f * x) = s at *
  have hN := hc.1
  refine ⟨by tauto, ?_⟩
  obtain ⟨N, hd⟩ : ∃ N, N = b * c + -1 * a * d := ⟨_, rfl⟩
  rw [← hd] at hN ⊢
  field_simp
  exact ⟨⟨hN, hN⟩, by linear_combination -d * hS - hd⟩

theorem rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_real : rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
