module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter04.Section04_07_08.Lemmas.LogarithmBranches -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_08.ProofsLogarithmicTrigAtTheCut -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRule015XPowerTimesPowerOfSinOfLinearInLogOfXPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules001To002WithPowersOfCosOrSinOfLinearInLogOfXInClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules003To004WithPowersOfCosOrSinOfLinearInLogOfXByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules005To013OfSinOrCosOfLinearInLogOfXPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_07_08.ProofsRules016To024OfXPower -- shake: keep (proof discovery)
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.8: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.body rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.result rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.pow_eq_of_zpow_eq (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜)) (r :=
      I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 1) = I.sin (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))))⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1)
      (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1)
      (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 2) = I.sin (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹ := zpow_eq_of_exponent_shift
      (n := k1) (L.pow.ne_zero _ _ H4) 1 (-2) (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d *
      (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hp6 := L.pow_eq_of_zpow_eq (v := I.sin (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 2)
      (r := I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.sin (d * (a + b * I.ln
      (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H2, H3⟩, hp2.1⟩, H1⟩, ⟨⟨H2, H3⟩, ⟨H2, H3⟩, hp3.1⟩, H1⟩, H1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((-(I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * b ^ 2 * d ^ 2 * n ^ 2
      * (k1 : 𝕜) * ((k1 : 𝕜) - 1))) / (I.sin (d * (a + b * I.ln (c * P.pow x n))) ^ 2 *
      (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln
      (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : I.sin (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.sin (d * (a + b * X2)) = X3 at *
  generalize X3 ^ k1 = X4 at *
  generalize I.cos (d * (a + b * X2)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction_holds_real : rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction.HoldsForAllExponents .real := rubi04_07_08Rule003PowerOfSinOfLinearInLogOfXPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.conditions rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.body rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.result rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.pow_eq_of_zpow_eq (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜)) (r :=
      I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1) k1 (L.pow.ne_zero _ _ H4)
      (by ring) (rfl)
  have hz1 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 1) = I.cos (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))))⁻¹ := zpow_eq_of_exponent_shift (n :=
      k1) (L.pow.ne_zero _ _ H4) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 1)
      (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hp4 := L.pow_eq_of_zpow_eq (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1)
      (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln
      (c * P.pow x n))))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ (k1 - 2) = I.cos (d * (a + b * I.ln
      (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹ := zpow_eq_of_exponent_shift
      (n := k1) (L.pow.ne_zero _ _ H4) 1 (-2) (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e :=
      (k1 : 𝕜) + -1 * 1 + -1) (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d *
      (a + b * I.ln (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hp6 := L.pow_eq_of_zpow_eq (v := I.cos (d * (a + b * I.ln (c * P.pow x n)))) (e := (k1 : 𝕜) + -1 * 2)
      (r := I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * (I.cos (d * (a + b * I.ln
      (c * P.pow x n))) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H2, H3⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨H2, H3⟩, hp2.1⟩, H1⟩, ⟨⟨⟨H2, H3⟩, hp3.1⟩, H2, H3⟩, H1⟩, H1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((-(I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ k1 * b ^ 2 * d ^ 2 * n ^ 2
      * (k1 : 𝕜) * ((k1 : 𝕜) - 1))) / (I.cos (d * (a + b * I.ln (c * P.pow x n))) ^ 2 *
      (b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1))) (L.fn.cos_sq_eq (d * (a + b * I.ln
      (c * P.pow x n)))) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : I.cos (d * (a + b * I.ln (c * P.pow x n))) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.cos (d * (a + b * X2)) = X3 at *
  generalize X3 ^ k1 = X4 at *
  generalize I.sin (d * (a + b * X2)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 * (k1 : 𝕜) ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction_holds_real : rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction.HoldsForAllExponents .real := rubi04_07_08Rule004PowerOfCosOfLinearInLogOfXPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.result rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm, Section04_07_08.sineExpression, Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN,
      Toolkit.sumExpression,
      Toolkit.productExpression, Toolkit.variableX,
      reciprocalExpression, Section04_07_08.bSquaredDSquaredNSquaredPlusOne,
      variableExpression, Section04_07_08.cosineExpression,
      aPlusBTimesLogarithmOfCTimesXPowerN, Toolkit.squareExpression,
      logarithmOfCoefficientTimesXPower, Toolkit.logarithmExpression, AllConditionsHold,
      ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true,
      false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨H2, H3⟩, H1⟩, ⟨H2, H3⟩, H1⟩, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.sin (d * (a + b * X2)) = X3 at *
  generalize I.cos (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm_holds_real : rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm.HoldsForAllExponents .real := (rubi04_07_08Rule001SinOfLinearInLogOfXPowerClosedForm_holds_of_laws InterpretationLaws.real .real).antiderivative_holds_of_no_integrals

theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.body rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.result rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm, Section04_07_08.cosineExpression, Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN,
      Toolkit.sumExpression,
      Toolkit.productExpression, Toolkit.variableX,
      reciprocalExpression, Section04_07_08.bSquaredDSquaredNSquaredPlusOne,
      variableExpression, Section04_07_08.sineExpression,
      aPlusBTimesLogarithmOfCTimesXPowerN, Toolkit.squareExpression,
      logarithmOfCoefficientTimesXPower, Toolkit.logarithmExpression, AllConditionsHold,
      ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true,
      false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have H1 := hc
  obtain ⟨H2, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨H2, H3⟩, H1⟩, ⟨H2, H3⟩, H1⟩, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize I.cos (d * (a + b * X2)) = X3 at *
  generalize I.sin (d * (a + b * X2)) = X4 at *
  generalize eD1 : b ^ 2 * d ^ 2 * n ^ 2 + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm_holds_real : rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm.HoldsForAllExponents .real := (rubi04_07_08Rule002CosOfLinearInLogOfXPowerClosedForm_holds_of_laws InterpretationLaws.real .real).antiderivative_holds_of_no_integrals

theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm.body
        rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm.result rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm, Toolkit.productExpression,
      variableExpression, Toolkit.variableX,
      Section04_07_08.sineExpression, Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN,
      Toolkit.sumExpression, exponentPlusOne,
      Section04_07_08.eTimesXPowerMPlusOne, reciprocalExpression,
      Section04_07_08.denominatorOfPowerTimesTrigOfLog, Section04_07_08.cosineExpression,
      Section04_07_08.conditionDenominatorOfPowerTimesTrigOfLogIsNonzero, aPlusBTimesLogarithmOfCTimesXPowerN,
      Toolkit.squareExpression, logarithmOfCoefficientTimesXPower,
      Toolkit.logarithmExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = e *
        (b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨⟨⟨hp1.1, H9, H10⟩, hn2⟩, ⟨hp1.1, H9, H10⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize I.sin (d * (a + b * X3)) = X4 at *
  generalize I.cos (d * (a + b * X3)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm_holds_real : rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm.HoldsForAllExponents .real :=
    (rubi04_07_08Rule013XPowerTimesSinOfLinearInLogOfXPowerClosedForm_holds_of_laws InterpretationLaws.real .real).antiderivative_holds_of_no_integrals

theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm.conditions rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm.body
        rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm.result rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm, Toolkit.productExpression,
      variableExpression, Toolkit.variableX,
      Section04_07_08.cosineExpression, Section04_07_08.dTimesAPlusBTimesLogOfCTimesXPowerN,
      Toolkit.sumExpression, exponentPlusOne,
      Section04_07_08.eTimesXPowerMPlusOne, reciprocalExpression,
      Section04_07_08.denominatorOfPowerTimesTrigOfLog, Section04_07_08.sineExpression,
      Section04_07_08.conditionDenominatorOfPowerTimesTrigOfLogIsNonzero, aPlusBTimesLogarithmOfCTimesXPowerN,
      Toolkit.squareExpression, logarithmOfCoefficientTimesXPower,
      Toolkit.logarithmExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn2 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 ≠ 0 := by
    rw [show b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = e *
        (b ^ 2 * d ^ 2 * n ^ 2 + m ^ 2 + 2 * m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨⟨⟨hp1.1, H9, H10⟩, hn2⟩, ⟨hp1.1, H9, H10⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize I.cos (d * (a + b * X3)) = X4 at *
  generalize I.sin (d * (a + b * X3)) = X5 at *
  generalize eD1 : b ^ 2 * d ^ 2 * e * n ^ 2 + e * (m + 1) ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm_holds_real : rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm.HoldsForAllExponents .real :=
    (rubi04_07_08Rule014XPowerTimesCosOfLinearInLogOfXPowerClosedForm_holds_of_laws InterpretationLaws.real .real).antiderivative_holds_of_no_integrals

end OSR.Rubi
