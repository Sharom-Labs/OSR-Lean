module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedNonzeroConjugate
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.2.1: the conjugate a - b sin(e + f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.conditions rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.body rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) hc.2.1) (by tauto) t).mono fun v hv => ?_
  exact ⟨by simp [DefinedWithPowers], by simpa [evalWithPowers, rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero] using hv⟩

theorem rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.conditions (undefinedAtZerosOf rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.body rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.excluded) rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.result rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨M, rfl⟩, b0, f0⟩ := hc
  obtain ⟨⟨hA, hn⟩, hB⟩ := hF
  have A0 := L.pow.ne_zero _ _ hA
  have hX : a ^ 2 + -1 * b ^ 2 * I.sin (e + f * x) ^ 2 = (a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)) := by ring
  have X0 : (a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)) ≠ 0 := mul_ne_zero A0 hB
  rw [hX, show -1 * (M : 𝕜) = ((-M : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨⟨hn, L.pow.int_defined _ _ hB⟩, L.pow.int_defined _ _ X0, L.alg.ne_zero _ _ (L.pow.int_defined _ _ X0)⟩, ?_⟩
  simp only [L.pow.pow_int]
  have z1 := zpow_ne_zero M A0
  have z2 := zpow_ne_zero M hB
  rw [zpow_neg, zpow_neg, mul_zpow]
  generalize (a + b * I.sin (e + f * x)) ^ M = Z at *
  generalize (a + -1 * b * I.sin (e + f * x)) ^ M = Y at *
  generalize P.pow (d * I.sin (e + f * x)) n = X
  field_simp

theorem rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.heads rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.heads], fun E _ => ⟨rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.heads rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero.heads], fun E _ => ⟨rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_02_01Rule094PowerOfLinearInSinTimesSinPowerRewritingWhereConjugateNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

end OSR.Rubi
