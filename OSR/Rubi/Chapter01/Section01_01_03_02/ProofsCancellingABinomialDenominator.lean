module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Recurrences cancelling a binomial denominator -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_03_02Rule100XPowerOverBinomialReduction with
  id := "integration.rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:109"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)] }

theorem rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions.conditions rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions.body rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions.result rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions.integrals :=
        by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions, rubi01_01_03_02Rule100XPowerOverBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨H4, hn3⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹
      * x) 1 (-1) 1 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m
      * (P.pow x n)⁻¹) 1 (-1) 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2]
  have hn2 := mul_ne_zero H4 hn3
  refine ⟨⟨hp3.1, H7, H8⟩, ⟨⟨hp1.1, hn2⟩, H4⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H7)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize eD1 : m + -1 * n + 1 = D1 at *
  generalize eD2 : a + b * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions_holds_real : rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions_holds_complex : rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule100XPowerOverBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex


def rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_03_02Rule101XPowerOverBinomialReduction with
  id := "integration.rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:78"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions.conditions rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions.body rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions.result rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions.integrals :=
        by
  refine L.reduction_holds (derivative% rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions, rubi01_01_03_02Rule101XPowerOverBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨H3, hn3⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n) (r := P.pow x m * P.pow x n) 1 1 0 H6 H7
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2]
  have hn2 := mul_ne_zero H3 hn3
  refine ⟨⟨hp3.1, H7, H8⟩, ⟨⟨hp1.1, hn2⟩, H3⟩, ?_⟩
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a + b * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions_holds_real : rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions_holds_complex : rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule101XPowerOverBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
