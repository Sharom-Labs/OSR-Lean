module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedNonzeroRadicands
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.HalfPowerDerivatives
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Rubi section 4.5.3.1: reductions with a square root of a + b csc(e + f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.conditions rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.body rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.excluded := by
  refine excludedPointsAreIsolatedForAllExponents_cosecant_sum (c := "a") (d := "b") (a := "e") (b := "f") L.fn (by decide) (by decide) (by decide) (by decide) fun env hc => ?_
  replace hc := L.allConditionsHold_of_conditions_with_heads hc
  slope_values [rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero] at hc
  obtain ⟨h2, hc⟩ := hc
  have a0 : env "a" ≠ 0 := by tauto
  refine ⟨a0, by tauto⟩

theorem rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.conditions (undefinedAtZerosOf rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.body rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.excluded) rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.result rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨h2, h3, a0, k0, f0⟩ := hc
  obtain ⟨⟨⟨⟨hd, hA⟩, -, hX⟩, -⟩, -, w0⟩ := hF
  have b0 : b ≠ 0 := fun hb => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [hb] at h2; linear_combination h2))
  have s0 := L.fn.csc_ne _ hd
  have hc := L.fn.cot_of _ s0
  have g1 := FunctionHasDerivativeAt.csc L.fn hd rfl
  have g2 := FunctionHasDerivativeAt.cot L.fn hc rfl
  have q : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; linear_combination -L.fn.sq (e + f * x)
  have hr := L.root_sq _ hA
  have r0 := L.root_ne_zero hA w0
  have v0 := L.pow.ne_zero _ _ hX
  have eX1 : P.pow (d * I.fn .csc (e + f * x)) (n + -1) = P.pow (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹ := by
    simpa using L.pow.pow_add_int (d * I.fn .csc (e + f * x)) n (-1) v0
  rw [eX1]
  exact ⟨⟨⟨⟨hc, hd, hX⟩, ⟨hd, hA⟩, mul_ne_zero (mul_ne_zero f0 k0) r0⟩, ⟨fun _ => g2, fun _ => g1⟩, fun _ => g1, fun _ => w0⟩,
    cosecant_half_power_derivative_identity h2 b0 v0 f0 k0 r0 hr q h3⟩

theorem rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.heads rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.heads], fun E _ => ⟨rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), (rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero_holds_of_laws (InterpretationLaws.realWithHeads E)).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.heads rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero.heads], fun E _ => ⟨rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), (rubi04_05_03_01Rule019SqrtOfLinearInCscTimesCscPowerTimesLinearInCscClosedFormWhereRadicandNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E)).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.conditions rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.body rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.excluded := by
  refine excludedPointsAreIsolatedForAllExponents_cosecant_sum (c := "a") (d := "b") (a := "e") (b := "f") L.fn (by decide) (by decide) (by decide) (by decide) fun env hc => ?_
  replace hc := L.allConditionsHold_of_conditions_with_heads hc
  slope_values [rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero] at hc
  obtain ⟨h2, hc⟩ := hc
  have a0 : env "a" ≠ 0 := by tauto
  refine ⟨a0, by tauto⟩

theorem rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.conditions (undefinedAtZerosOf rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.body rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.excluded) rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.result rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨h2, a0, k0, f0⟩ := hc
  obtain ⟨⟨⟨⟨hd, hA⟩, -, hX⟩, -⟩, -, w0⟩ := hF
  have b0 : b ≠ 0 := fun hb => a0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [hb] at h2; linear_combination h2))
  have s0 := L.fn.csc_ne _ hd
  have hc := L.fn.cot_of _ s0
  have g1 := FunctionHasDerivativeAt.csc L.fn hd rfl
  have g2 := FunctionHasDerivativeAt.cot L.fn hc rfl
  have q : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; linear_combination -L.fn.sq (e + f * x)
  have hr := L.root_sq _ hA
  have r0 := L.root_ne_zero hA w0
  have v0 := L.pow.ne_zero _ _ hX
  have eX1 : P.pow (d * I.fn .csc (e + f * x)) (n + -1) = P.pow (d * I.fn .csc (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹ := by
    simpa using L.pow.pow_add_int (d * I.fn .csc (e + f * x)) n (-1) v0
  rw [eX1]
  refine ⟨⟨⟨hd, hA⟩, hd, hX⟩, ⟨⟨⟨⟨hc, hd, hX⟩, ⟨hd, hA⟩, mul_ne_zero (mul_ne_zero f0 k0) r0⟩, mul_ne_zero b0 k0⟩, ⟨fun _ => g2, fun _ => g1⟩, fun _ => g1, fun _ => w0⟩, ?_⟩
  rw [cosecant_half_power_derivative_identity (A := -2 * a * B * n * (b * (2 * n + 1))⁻¹) h2 b0 v0 f0 k0 r0 hr q (by field_simp; ring)]
  generalize 2 * n + 1 = k at *
  field_simp
  ring

theorem rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.heads rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.heads], fun E _ => ⟨rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero_excluded_points_isolated (InterpretationLaws.realWithHeads E), (rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero_holds_of_laws (InterpretationLaws.realWithHeads E))⟩⟩

theorem rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.heads rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero.heads], fun E _ => ⟨rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero_excluded_points_isolated (InterpretationLaws.complexWithHeads E), (rubi04_05_03_01Rule021SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReductionWhereRadicandNonzero_holds_of_laws (InterpretationLaws.complexWithHeads E))⟩⟩

end OSR.Rubi
