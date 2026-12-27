module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules001To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 7.2.6 #7 test its parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0 7.2.6 #7, with the conditions on its denominators only: only `c^2 = 1` and `d ≠ 0` is left. -/
def rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction with
  id := rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.2.6 #7, with the conditions on its denominators only"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1), .ne (.var "d") (.int 0)] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.heads : List HeadSemantics := rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads

theorem rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.conditions (undefinedAtZerosOf rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.body rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.excluded) rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.result
        rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  simp only [show (-1 + c + d * x ^ 2 : 𝕜) = -1 + (c + d * x ^ 2) from by ring]
  simp only [show (1 + c + d * x ^ 2 : 𝕜) = 1 + (c + d * x ^ 2) from by ring]
  have hp1 := L.shift (v := a + b * I.fn .arccosh (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b * I.fn .arccosh (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccosh (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * ((a + b
      * I.fn .arccosh (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccosh (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * ((a + b * I.fn .arccosh (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : -1 + (c + d * x ^ 2) ≠ 0 := neg_one_add_ne_zero_of_arccosh_quadratic hc (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : -1 + (c + d * x ^ 2) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : d * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d * x ^ 2)) 2 ≠ 0 := by
    rw [show d * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d * x ^ 2)) 2 = d * x
        * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (hc.root _ H5).2.1) ((hc.root _ H5).2.2)))) ((L.root_ne_zero
        (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).1) hn4))
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨H5, hp1.1⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2) (by ring))
      (hc.root _ H5).1), (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).2.1)⟩,
      hn5⟩, fun _ => FunctionHasDerivativeAt.arccosh hc H5 hn1 rfl, fun _ => FunctionHasDerivativeAt.arccosh hc H5 hn1 rfl,
      fun _ => hn1, fun _ => (hc.root _ H5).2.2⟩, ?_⟩
  have hs1 := L.root_sq (-1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).1))
  refine eq_of_eq_add_mul_sub ((4 * P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * b ^ 2 * n
      * (n - 1)) / (I.root (-1 + (c + d * x ^ 2)) 2 ^ 2 * (a + I.fn .arccosh (c + d * x ^ 2)
      * b) ^ 2)) hs1 ?_
  have hs2 := L.root_sq (1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H5).2.1))
  refine eq_of_eq_add_mul_sub ((4 * P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * b ^ 2 * n
      * (n - 1) * (c + d * x ^ 2 - 1)) / (I.root (1 + (c + d * x ^ 2)) 2 ^ 2
      * I.root (-1 + (c + d * x ^ 2)) 2 ^ 2 * (a + I.fn .arccosh (c + d * x ^ 2) * b) ^ 2)) hs2 ?_
  refine eq_of_eq_add_mul_sub ((4 * P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * b * n * (-(a * c
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2) - a * d * x ^ 2
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 - I.fn .arccosh (c + d
      * x ^ 2) * b * c * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 - I.fn .arccosh (c + d * x ^ 2) * b * d * x ^ 2 * I.root (1 + (c + d
      * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 + b * c ^ 2 * n - b * c ^ 2 + 2 * b * c * d
      * n * x ^ 2 - 2 * b * c * d * x ^ 2 + b * d ^ 2 * n * x ^ 4 - b * d ^ 2 * x ^ 4 - b
      * n + b)) / (I.root (1 + (c + d * x ^ 2)) 2 ^ 2 * I.root (-1 + (c + d * x ^ 2)) 2 ^ 2
      * (a + I.fn .arccosh (c + d * x ^ 2) * b) ^ 2 * (c + d * x ^ 2 - 1) * (c + d
      * x ^ 2 + 1))) hq1 ?_
  have hx1 : I.root (1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H5).2.1) ((hc.root _ H5).2.2))
  have hx2 : I.root (-1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H5).1) hn4)
  have hx3 : a + b * I.fn .arccosh (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx4 : 1 + (c + d * x ^ 2) ≠ 0 := (hc.root _ H5).2.2
  rw [show a + I.fn .arccosh (c + d * x ^ 2) * b = a + b * I.fn .arccosh (c + d * x ^ 2) by ring]
  rw [show c + d * x ^ 2 - 1 = -1 + (c + d * x ^ 2) by ring]
  rw [show c + d * x ^ 2 + 1 = 1 + (c + d * x ^ 2) by ring]
  generalize I.fn .arccosh (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (-1 + (c + d * x ^ 2)) 2 = X3 at *
  generalize I.root (1 + (c + d * x ^ 2)) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -1 + (c + d * x ^ 2) = D2 at *
  generalize eD3 : 1 + (c + d * x ^ 2) = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.heads rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.heads, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.heads rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions.heads, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi07_02_06Rule007PowerOfLinearInArccoshOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

end OSR.Rubi
