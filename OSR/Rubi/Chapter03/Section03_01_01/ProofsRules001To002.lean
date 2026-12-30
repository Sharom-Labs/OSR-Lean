module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_01.StatedRules001To006
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter03.Section03_01_01.ProofsLogarithmAtTheMovingCut -- shake: keep (proof discovery)

import OSR.Rubi.Chapter03.Section03_01_01.ProofsRules001To003OfPowerOfLinearInLogOfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.1: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.conditions rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.body rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.result rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction, Section03_01_01.aPlusBTimesLogOfCTimesXPowerN, variableExpression,
      Toolkit.sumExpression,
      Toolkit.productExpression,
      Toolkit.variableX,
      Toolkit.logarithmExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨Hg1, k1, hi1⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.ln (c * P.pow x n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c * P.pow x n))⁻¹) 1
      (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.ln (c * P.pow x n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c * P.pow x n))⁻¹) 1
      (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨H1, H2⟩, hp3.1⟩, ⟨⟨⟨H1, H2⟩, H3⟩, fun _ => FunctionHasDerivativeAt.ln lc H2 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H2) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize P.pow (a + b * X2) ((k1 : 𝕜) / 2) = X3 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction_holds_real : rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction.HoldsForAllExponents .real := rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi03_01_01Rule001LogOfXPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_01Rule001LogOfXPowerClosedForm.conditions rubi03_01_01Rule001LogOfXPowerClosedForm.body rubi03_01_01Rule001LogOfXPowerClosedForm.result rubi03_01_01Rule001LogOfXPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_01Rule001LogOfXPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_01Rule001LogOfXPowerClosedForm, logarithmOfCoefficientTimesXPower,
      Toolkit.sumExpression,
      Toolkit.productExpression, Toolkit.variableX,
      variableExpression, Toolkit.logarithmExpression,
      AllConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true,
      false_and, false_or, Int.reduceNeg, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "n" = n at *
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨H1, H2⟩, fun _ => FunctionHasDerivativeAt.ln lc H2 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H2) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  field_simp
  ring

theorem rubi03_01_01Rule001LogOfXPowerClosedForm_holds_real : rubi03_01_01Rule001LogOfXPowerClosedForm.HoldsForAllExponents .real := (rubi03_01_01Rule001LogOfXPowerClosedForm_holds_of_laws InterpretationLaws.real .real).antiderivative_holds_of_no_integrals

end OSR.Rubi
