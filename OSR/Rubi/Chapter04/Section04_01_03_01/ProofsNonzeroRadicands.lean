module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedNonzeroRadicands
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfPowerDerivatives
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.3.1: reductions with a square root of a + b sin(e + f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.conditions rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.body rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.excluded := by
  refine excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (c := "a") (d := "b") (a := "e") (b := "f") L.fn (by decide) (by decide) (by decide) (by decide) fun env hc => ?_
  replace hc := L.allConditionsHold_of_conditions_with_heads hc
  slope_values [rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero] at hc
  obtain ⟨h2, hc⟩ := hc
  have a0 : env "a" ≠ 0 := by tauto
  refine ⟨fun h => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h] at h2; linear_combination h2)), by tauto⟩

theorem rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.conditions (undefinedAtZerosOf rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.body rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.excluded) rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.result rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨h2, h3, a0, k0, f0, d0⟩ := hc
  obtain ⟨⟨hA, hX⟩, w0⟩ := hF
  have b0 : b ≠ 0 := fun hb => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [hb] at h2; linear_combination h2))
  have q := L.fn.sq (e + f * x)
  have hr := L.root_sq _ hA
  have r0 := L.root_ne_zero hA w0
  have v0 := L.pow.ne_zero _ _ hX
  have hX1 : P.powDefined (c + d * I.sin (e + f * x)) (n + 1) := by simpa using L.pow.shift_defined _ _ 1 hX
  have eX1 : P.pow (c + d * I.sin (e + f * x)) (n + 1) = P.pow (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x)) := by
    simpa using L.pow.pow_add_int (c + d * I.sin (e + f * x)) n 1 v0
  rw [show n + 1 + -1 = n by ring, eX1]
  exact ⟨⟨⟨hX1, hA, mul_ne_zero (mul_ne_zero (mul_ne_zero d0 f0) k0) r0⟩, fun _ => w0⟩,
    sine_half_power_derivative_identity h2 b0 d0 f0 k0 r0 hr q h3⟩

theorem rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.heads rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.heads], fun E _ => ⟨rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), (rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero_holds_of_laws (InterpretationLaws.realWithHeads E)).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.heads rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero.heads], fun E _ => ⟨rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), (rubi04_01_03_01Rule014SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinClosedFormWhereRadicandNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E)).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.conditions rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.body rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.excluded := by
  refine excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (c := "a") (d := "b") (a := "e") (b := "f") L.fn (by decide) (by decide) (by decide) (by decide) fun env hc => ?_
  replace hc := L.allConditionsHold_of_conditions_with_heads hc
  slope_values [rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero] at hc
  obtain ⟨h2, hc⟩ := hc
  have a0 : env "a" ≠ 0 := by tauto
  refine ⟨fun h => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h] at h2; linear_combination h2)), by tauto⟩

theorem rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.conditions (undefinedAtZerosOf rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.body rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.excluded) rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.result rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨h2, a0, k0, f0, d0⟩ := hc
  obtain ⟨⟨hA, hX⟩, w0⟩ := hF
  have b0 : b ≠ 0 := fun hb => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [hb] at h2; linear_combination h2))
  have q := L.fn.sq (e + f * x)
  have hr := L.root_sq _ hA
  have r0 := L.root_ne_zero hA w0
  have v0 := L.pow.ne_zero _ _ hX
  have hX1 : P.powDefined (c + d * I.sin (e + f * x)) (n + 1) := by simpa using L.pow.shift_defined _ _ 1 hX
  have eX1 : P.pow (c + d * I.sin (e + f * x)) (n + 1) = P.pow (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x)) := by
    simpa using L.pow.pow_add_int (c + d * I.sin (e + f * x)) n 1 v0
  rw [show n + 1 + -1 = n by ring, eX1]
  refine ⟨⟨hA, hX⟩, ⟨⟨⟨hX1, hA, mul_ne_zero (mul_ne_zero (mul_ne_zero d0 f0) k0) r0⟩, mul_ne_zero (mul_ne_zero b0 d0) k0⟩, fun _ => w0⟩, ?_⟩
  rw [sine_half_power_derivative_identity (A := B * (b * c + -1 * 2 * a * d * (n + 1)) * (b * d * (2 * n + 3))⁻¹) h2 b0 d0 f0 k0 r0 hr q (by field_simp; ring)]
  generalize 2 * n + 3 = k at *
  field_simp
  ring

theorem rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.heads rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.heads], fun E _ => ⟨rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), (rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero_holds_of_laws (InterpretationLaws.realWithHeads E))⟩⟩

theorem rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.heads rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero.heads], fun E _ => ⟨rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), (rubi04_01_03_01Rule016SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWhereRadicandNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E))⟩⟩

end OSR.Rubi
