module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules001To021
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

@[expose] public section

/-! # Raising the power of a quadratic inverse hyperbolic cosine -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Raise the exponent by two wherever the reduction divisor is nonzero. -/
def rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction with
    id := "integration.rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor"
    conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
      .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2))
        (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int 0),
      .ne (.var "d") (.int 0)]
    description := "Raise the arccosh power by two, with a nonzero reduction divisor" }

def rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.heads : List HeadSemantics := []

private theorem rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.conditions (undefinedAtZerosOf rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.body rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.excluded) rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.result
        rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor, rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hdiv, H4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H5⟩ := hF
  simp only [show (-1 + c + d * x ^ 2 : 𝕜) = -1 + (c + d * x ^ 2) from by ring]
  simp only [show (1 + c + d * x ^ 2 : 𝕜) = 1 + (c + d * x ^ 2) from by ring]
  have hp1 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 2) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 2 + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (a + b
      * I.fn .arccosh (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccosh (c + d
      * x ^ 2)) (e := n + 1 + -1) (r := P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hdiv)
  have hn2 : n + 2 ≠ 0 := right_ne_zero_of_mul hdiv
  have H2 : b ≠ 0 := fun h => hdiv (by simp [h])
  have hn3 : 4 * b ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show 4 * b ^ 2 * (n + 1) * (n + 2) = 4 * (n + 1) * (n + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : -1 + (c + d * x ^ 2) ≠ 0 := neg_one_add_ne_zero_of_arccosh_quadratic hc (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.1) H4 H5 (by ring)
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : -1 + (c + d * x ^ 2) ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn8 : 2 * b * (n + 1) * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d
      * x ^ 2)) 2 ≠ 0 := by
    rw [show 2 * b * (n + 1) * x * I.root (-1 + (c + d * x ^ 2)) 2 * I.root (1 + (c + d
        * x ^ 2)) 2 = 2 * b * x * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d
        * x ^ 2)) 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H5))
        ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1)
        ((hc.root _ H6).2.2)))) ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
        (hc.root _ H6).1) hn7))) (hn1)
  refine ⟨⟨H6, hp1.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨H6, hp2.1⟩,
      ⟨(Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1),
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1)⟩, hn8⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arccosh hc H6 hn4 rfl, fun _ => FunctionHasDerivativeAt.arccosh hc H6 hn4 rfl, fun _ => hn4,
      fun _ => (hc.root _ H6).2.2⟩, ?_⟩
  have hs1 := L.root_sq (-1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1))
  refine eq_of_eq_add_mul_sub ((-P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n) / I.root (-1 + (c + d
      * x ^ 2)) 2 ^ 2) hs1 ?_
  have hs2 := L.root_sq (1 + (c + d
      * x ^ 2)) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1))
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (c + d
      * x ^ 2 - 1))) / (I.root (1 + (c + d * x ^ 2)) 2 ^ 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 ^ 2)) hs2 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c + d * x ^ 2)) n * (-(a * c
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2) - a * d * x ^ 2
      * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 - I.fn .arccosh (c + d
      * x ^ 2) * b * c * I.root (1 + (c + d * x ^ 2)) 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 - I.fn .arccosh (c + d * x ^ 2) * b * d * x ^ 2 * I.root (1 + (c + d
      * x ^ 2)) 2 * I.root (-1 + (c + d * x ^ 2)) 2 + b * c ^ 2 * n + b * c ^ 2 + 2 * b * c * d
      * n * x ^ 2 + 2 * b * c * d * x ^ 2 + b * d ^ 2 * n * x ^ 4 + b * d ^ 2 * x ^ 4 - b
      * n - b))) / (b * (n + 1) * I.root (1 + (c + d * x ^ 2)) 2 ^ 2 * I.root (-1 + (c + d
      * x ^ 2)) 2 ^ 2 * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1))) hq1 ?_
  have hx1 : I.root (1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H6).2.1) ((hc.root _ H6).2.2))
  have hx2 : I.root (-1 + (c + d
      * x ^ 2)) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H6).1) hn7)
  have hn9 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn10 : n + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx3 : 1 + (c + d * x ^ 2) ≠ 0 := (hc.root _ H6).2.2
  rw [show c + d * x ^ 2 - 1 = -1 + (c + d * x ^ 2) by ring]
  rw [show c + d * x ^ 2 + 1 = 1 + (c + d * x ^ 2) by ring]
  generalize I.fn .arccosh (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (-1 + (c + d * x ^ 2)) 2 = X3 at *
  generalize I.root (1 + (c + d * x ^ 2)) 2 = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  generalize eD3 : -1 + (c + d * x ^ 2) = D3 at *
  generalize eD4 : 1 + (c + d * x ^ 2) = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.heads rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor_holds_of_laws (InterpretationLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.heads rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi07_02_06Rule016PowerOfLinearInArccoshOfQuadraticBinomialReductionWithNonzeroRaisingDivisor_holds_of_laws (InterpretationLaws.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩⟩

end OSR.Rubi
