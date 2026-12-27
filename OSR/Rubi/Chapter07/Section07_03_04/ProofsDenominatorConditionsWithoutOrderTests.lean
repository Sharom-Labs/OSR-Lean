module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules030To044WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules057To067WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ReductionFormula

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 7.3.4 #39, #63 and #69 test their parameters to decide when to use the formula.
Where Rubi asks for an exponent below -1 or above 0, the variants `DenominatorConditions` only ask that the result doesn't divide by zero: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.4 #39, with the conditions on its denominators only: only `c^2 d + e = 0` and `p + 1 ≠ 0` and `d ≠ 0` and `b ≠ 0` and `c ≠ 0` is left. -/
def rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction with
  id := rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #39, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.app2 .add (.var "p") (.int (1))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

theorem rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions.conditions rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions.body
        rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions.result rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions, rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨hq1, Hd1, H1, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, H6, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H6, hp2.1⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl⟩,
      ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions_holds_real : rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions.HoldsForAllExponents .real :=
    rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions_holds_complex : rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.4 #63, with the conditions on its denominators only: only `c^2 d + e = 0` and `p + 1 ≠ 0` and `b ≠ 0` and `c ≠ 0` and `d ≠ 0` is left. -/
def rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction with
  id := rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #63, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .ne (.app2 .add (.var "p") (.int (1))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.conditions rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.body rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.result rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions, rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hd1, H3, H4, H5⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := variableM + -1) (r := P.pow (f * x) variableM * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := variableM + -1 * 1) (r := P.pow (f * x) variableM * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (f * x) variableM = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_real : rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule063XPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

/-- Rubi 4.17.3.0 7.3.4 #69, with the conditions on its denominators only: only `c^2 d + e = 0` and `p + 1 ≠ 0` and `p ≠ -2` and `b ≠ 0` and `c ≠ 0` and `d ≠ 0` is left. -/
def rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions : CalculusRule := { rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction with
  id := rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.4 #69, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.app2 .add (.var "p") (.int (1))) (.int 0), .ne (.var "p") (.int (-2)), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions.conditions rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions.body
        rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions.result rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions, rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hd1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 2 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => Hd1 (by linear_combination h)
  have hn2 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn3 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn4 : b * variableC * d * (p + 1) * (d + (-(variableC ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) * (d + (-(variableC ^ 2 * d)) * x ^ 2) = (-1) * (p + 1) * b * variableC * d ^ 2
        * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) (hn1)) (H2)) (H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn5 : p + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : b ^ 2 * (-(variableC ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(variableC ^ 2 * d)) * x ^ 2) ≠ 0 := by
    rw [show b ^ 2 * (-(variableC ^ 2 * d)) * (p + 1) * (p + 2) * (d + (-(variableC ^ 2 * d)) * x ^ 2) = (p + 1)
        * (p + 2) * b ^ 2 * variableC ^ 2 * d ^ 2 * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn5))
        (pow_ne_zero _ H2)) (pow_ne_zero _ H3)) (pow_ne_zero _ H4)) (hn2)) (hn3)
  have hn7 : b ^ 2 * (p + 1) * (p + 2) ≠ 0 := by
    rw [show b ^ 2 * (p + 1) * (p + 2) = (p + 1) * (p + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn5)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H6, hp2.1⟩, H8⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn4⟩, ⟨H6, hp2.1⟩, hn6⟩, hn7⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl, fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl⟩, ?_⟩
  have hn8 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  have hn9 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn10 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := by
    rw [show d + (-(variableC ^ 2 * d)) * x ^ 2 = (-1) * d * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)) (hn3)
  have hn11 : p + 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  generalize eD4 : p + 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions_holds_real : rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions.HoldsForAllExponents .real :=
    rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions_holds_complex : rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule069XTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
