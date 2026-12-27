module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules030To044WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules057To067WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ReductionFormula

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 7.3.4 #34, #38, #40, #64, #72, #90 and #100 test their parameters to decide when to use the formula.
Where Rubi asks for an exponent below -1 or above 0, the variants `DenominatorConditions` only ask that the result doesn't divide by zero: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.4 #40, with the conditions on its denominators only: only `c^2 d + e = 0` and `p + 1 ≠ 0` and `d ≠ 0` and `b ≠ 0` and `c ≠ 0` is left. -/
def rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with
  id := rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #40, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.app2 .add (.var "p") (.int (1))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

theorem rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.conditions rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.body
        rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.result rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions, rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨hq1, Hd1, H1, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, ⟨H6, H7⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, ⟨H6, H7⟩, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => H6 (by linear_combination variableC * h)
  have hn5 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn5) (hn6)) (mul_ne_zero (pow_ne_zero _ H4) (pow_ne_zero _ hn4))
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(variableC * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_real : rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.HoldsForAllExponents .real :=
    rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_complex : rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

/-- Rubi 4.17.3.0 7.3.4 #34, with the conditions on its denominators only: only `c^2 d + e = 0` and `q + 1 ≠ 0` is left. -/
def rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction with
  id := rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #34, with the conditions on its denominators only"
  conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .ne (.app2 .add (.var "q") (.int (1))) (.int 0)] }

theorem rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.conditions rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.body rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.result rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions, rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Hd1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H2, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : q + 1 ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn4 : 4 * c * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * c * d * (q + 1) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * d * (q + 1) = 2 * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨hp1.1, H3, H4⟩, ⟨⟨⟨⟨hp1.1, hn4⟩, ⟨hp1.1, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H3 (by linear_combination c * h)
  have hn7 : q + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn1)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_real : rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_complex : rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

/-- Rubi 4.17.3.0 7.3.4 #72, with the conditions on its denominators only: only `c^2 d + e = 0` and `q + 1 ≠ 0` is left. -/
def rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction with
  id := rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #72, with the conditions on its denominators only"
  conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .ne (.app2 .add (.var "q") (.int (1))) (.int 0)] }

theorem rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.conditions rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.body rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.result rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions, rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, Hd1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨H2, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn2 : q + 1 ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn3 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn4 : 4 * c ^ 3 * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * c ^ 3 * d * (q + 1) ^ 2 = 4 * d * (q + 1) ^ 2 * c ^ 3 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ hn2))
        (pow_ne_zero _ hn3)
  have hn5 : 2 * c ^ 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * c ^ 2 * d * (q + 1) = 2 * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  refine ⟨⟨hp1.1, H3, H4⟩, ⟨⟨⟨⟨hp1.1, hn4⟩, ⟨hp1.1, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : x ≠ 0 := fun h => H3 (by linear_combination c * h)
  have hn7 : q + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn9 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn8) (hn9)) (mul_ne_zero (pow_ne_zero _ hn3)
        (pow_ne_zero _ hn6))
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X2 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_real : rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_complex : rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccothReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

/-- Rubi 4.17.3.0 7.3.4 #38, with the conditions on its denominators only: only `c^2 d + e = 0` and `q + 1 ≠ 0` and `d ≠ 0` and `c ≠ 0` is left. -/
def rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with
  id := rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #38, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.app2 .add (.var "q") (.int (1))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "c") (.int 0)] }

theorem rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.conditions rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.body rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.result rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions, rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨hq1, Hd1, H2, H5⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC
      * x)⁻¹) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC * x)⁻¹) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : q + 1 ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn2 : 4 * variableC * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * variableC * d * (q + 1) ^ 2 = 4 * variableC * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H2)) (pow_ne_zero _ hn1)
  have hn3 : 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * d * (q + 1) = 2 * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  have hn4 : 4 * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * (q + 1) ^ 2 = 4 * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn1)
  refine ⟨⟨⟨hp1.1, ⟨H7, H8⟩, H9⟩, H6, ⟨H7, H8⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, ⟨H7, H8⟩, hp2.1⟩, hn2⟩,
      ⟨hp1.1, ⟨H7, H8⟩, H9⟩, hn3⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H8 rfl,
      fun _ => FunctionHasDerivativeAt.arctanh ic H8 rfl⟩, ?_⟩
  have hn5 : x ≠ 0 := fun h => H7 (by linear_combination variableC * h)
  have hx1 : a + b * I.fn .arctanh (variableC * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn8 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn6) (hn7)) (mul_ne_zero (pow_ne_zero _ H5) (pow_ne_zero _ hn5))
  have hn9 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : q + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_real : rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_complex : rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0 7.3.4 #64, with the conditions on its denominators only: only `c^2 d + e = 0` and `p + 1 ≠ 0` and `b ≠ 0` and `c ≠ 0` and `d ≠ 0` is left. -/
def rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReduction with
  id := rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #64, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.app2 .add (.var "p") (.int (1))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions.conditions rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions.body rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions.result rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions, rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hd1, H3, H4, H5⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := variableM + -1) (r := P.pow (f * x) variableM * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := variableM + -1 * 1) (r := P.pow (f * x) variableM * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, ⟨H8, H9⟩, hp1.1⟩, ⟨⟨⟨⟨H7, ⟨H8, H9⟩, hp1.1⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H9 rfl⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H9) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (mul_ne_zero (pow_ne_zero _ H4) (pow_ne_zero _ hn3))
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (f * x) variableM = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(variableC * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions_holds_real : rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule064XPowerTimesPowerOfLinearInArccothOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.4 #90, with the conditions on its denominators only: only `c^2 d + e = 0` and `m ≠ 0` is left. -/
def rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction with
  id := rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #90, with the conditions on its denominators only"
  conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .ne (.var "m") (.int 0)] }

theorem rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.conditions rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.body rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.result rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions, rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, rootExpression, AllConditionsHold,
      ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hd1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H1, ⟨H2, H3⟩, H4⟩, H5, H6⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H5 H6
  have hp1 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f * x)⁻¹) 1
      (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1 * 1 + -1) (r := P.pow (f * x) m *
      ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f * x) (e := m + -1 * 2) (r := P.pow (f * x) m * ((f * x) ^ 2)⁻¹) 1
      (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : d ≠ 0 := fun h => hn1 (by linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : m ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn4 : c ≠ 0 := fun h => H2 (by linear_combination x * h)
  have hn5 : c ^ 2 * d * m ≠ 0 := by
    rw [show c ^ 2 * d * m = d * m * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (hn3)) (pow_ne_zero _ hn4)
  have hn6 : c * m ≠ 0 := by
    rw [show c * m = c * m by ring]
    exact mul_ne_zero (hn4) (hn3)
  have hn7 : c ^ 2 * m ≠ 0 := by
    rw [show c ^ 2 * m = m * c ^ 2 by ring]
    exact mul_ne_zero (hn3) (pow_ne_zero _ hn4)
  refine ⟨⟨⟨⟨hp1.1, ⟨H2, H3⟩, hp4.1⟩, H5, H6⟩, ⟨hp5.1, ⟨H2, H3⟩, H4⟩, H5, H6⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H5⟩,
      ⟨H2, H3⟩, H4⟩, hn5⟩, hn6⟩, hn7⟩, fun _ => hn1, fun _ => FunctionHasDerivativeAt.arctanh ic H3 rfl⟩, ?_⟩
  have hn8 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn9 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn10 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn11 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H3) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn12 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn10) (hn11)) (mul_ne_zero (pow_ne_zero _ hn4)
        (pow_ne_zero _ hn9))
  have hs1 := L.root_sq _ H5
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  have hn13 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn10)) (hn11)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn13
  obtain rfl : d = X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) := (eq_div_iff hd_hs1).2
      (by linear_combination -hs1)
  generalize eD1 : X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X4 ^ 2 /
      (-(c ^ 2 * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_real : rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

/-- Rubi 4.17.3.0 7.3.4 #100, with the conditions on its denominators only: only `c^2 d + e = 0` and `m + 1 ≠ 0` is left. -/
def rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction with
  id := rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #100, with the conditions on its denominators only"
  conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .ne (.app2 .add (.var "m") (.int (1))) (.int 0)] }

theorem rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.conditions rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.body rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.result rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.integrals :=
        by
  refine L.reduction_holds (derivative% rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions, rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, rootExpression, AllConditionsHold,
      ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
      Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
      Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hd1⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H2, ⟨H3, H4⟩, H5⟩, H6, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f * x) (e := m + 2) (r := P.pow (f * x) m * (f * x) ^ 2) 1 2 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : d ≠ 0 := fun h => hn1 (by linear_combination -((c * x - 1) * (c * x + 1)) * h)
  have hn3 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination x * h)
  have hn4 : m + 1 ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn5 : d * f * (m + 1) ≠ 0 := by
    rw [show d * f * (m + 1) = d * f * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (hn2) (hn3)) (hn4)
  have hn6 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (hn3) (hn4)
  have hn7 : f ^ 2 * (m + 1) ≠ 0 := by
    rw [show f ^ 2 * (m + 1) = (m + 1) * f ^ 2 by ring]
    exact mul_ne_zero (hn4) (pow_ne_zero _ hn3)
  refine ⟨⟨⟨⟨hp1.1, ⟨H3, H4⟩, hp4.1⟩, H6, H7⟩, ⟨hp5.1, ⟨H3, H4⟩, H5⟩, H6, H7⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩,
      ⟨H3, H4⟩, H5⟩, hn5⟩, hn6⟩, hn7⟩, fun _ => hn1, fun _ => FunctionHasDerivativeAt.arctanh ic H4 rfl⟩, ?_⟩
  have hn8 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn9 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination f * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn10 : c * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x - 1) * ((c * x + 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn11 : c * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H4) (by
    rw [show 1 - (c * x)⁻¹ ^ 2 = (c * x + 1) * ((c * x - 1) / (c ^ 2 * x ^ 2)) by
        (field_simp <;> ring), h, zero_mul])
  have hn12 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x)⁻¹ ^ 2 = ((c * x - 1) * (c * x + 1)) / (c ^ 2 * x ^ 2) by
        (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (hn10) (hn11)) (mul_ne_zero (pow_ne_zero _ hn8)
        (pow_ne_zero _ hn9))
  have hn13 : m + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  have hn14 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := by
    rw [show (-(c ^ 2 * x ^ 2) + 1) = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn10)) (hn11)
  have hd_hs1 : (-(c ^ 2 * x ^ 2) + 1) ≠ 0 := hn14
  obtain rfl : d = X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) := (eq_div_iff hd_hs1).2
      (by linear_combination -hs1)
  generalize eD1 : X4 ^ 2 / (-(c ^ 2 * x ^ 2) + 1) + (-(c ^ 2 * (X4 ^ 2 /
      (-(c ^ 2 * x ^ 2) + 1)))) * x ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : 1 + -(c * x)⁻¹ ^ 2 = D3 at *
  generalize eD4 : m + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_real : rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
