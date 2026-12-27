module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules001To037
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.ReductionScale

@[expose] public section

/-! # Upward exponent shifts for inverse sine and cosine of a quadratic -/

namespace OSR.Rubi

open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction with
  id := "integration.rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:26"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "n") (.int (-1)), .ne (.var "n") (.int (-2)),
    .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.conditions (undefinedAtZerosOf rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.body rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.excluded) rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.result
        rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions, rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + 2) (r := P.pow (a + b
      * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d * x ^ 2)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + 2 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b
      * I.fn .arcsin (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + 1 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => Ho1 (by linear_combination h)
  have hn2 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 4 * b ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show 4 * b ^ 2 * (n + 1) * (n + 2) = 4 * (n + 1) * (n + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : 2 * b * d * (n + 1) * x ≠ 0 := by
    rw [show 2 * b * d * (n + 1) * x = 2 * b * d * x * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)) (hn1)
  have hn5 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.1) H4 H5 (by ring)
  have hn6 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn5 (by linear_combination h + (-1) * hq1)
  have hn7 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination -(d * x ^ 2) * h)
  have hn8 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H5)) (hn7)
  refine ⟨⟨H6, hp1.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ H6)), H6, hp2.1⟩, hn4⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arcsin ic H6 hn5 rfl, fun _ => hn8, fun _ => FunctionHasDerivativeAt.arcsin ic H6 hn5 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + I.fn .arcsin (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n + 4 * b * c + 2 * b * d * n
      * x ^ 2 + 2 * b * d * x ^ 2)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (n + 1) * (2
      * c + d * x ^ 2))) (show I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2
      * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H6)))
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n
      * (a + I.fn .arcsin (c + d * x ^ 2) * b)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n
      * (a + I.fn .arcsin (c + d * x ^ 2) * b))) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hq1 ?_
  have hn9 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn10 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn11 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn9)) (hn10)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H6)) hn11)
  have hn12 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn13 : n + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn14 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.fn .arcsin (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  generalize eD3 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D3 at *
  generalize eD4 : 2 * c + d * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

def rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions : CalculusRule := { rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction with
  id := "integration.rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:27"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1),
    .ne (.var "n") (.int (-1)), .ne (.var "n") (.int (-2)),
    .ne (.var "b") (.int 0), .ne (.var "d") (.int 0)] }

noncomputable def rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.conditions (undefinedAtZerosOf rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.body rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.excluded) rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.result
        rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions, rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + 2) (r := P.pow (a + b
      * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d * x ^ 2)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + 2 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b
      * I.fn .arccos (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + 1 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => Ho1 (by linear_combination h)
  have hn2 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 4 * b ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show 4 * b ^ 2 * (n + 1) * (n + 2) = 4 * (n + 1) * (n + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : 2 * b * d * (n + 1) * x ≠ 0 := by
    rw [show 2 * b * d * (n + 1) * x = 2 * b * d * x * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)) (hn1)
  have hn5 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.1) H4 H5 (by ring)
  have hn6 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn5 (by linear_combination h + (-1) * hq1)
  have hn7 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination -(d * x ^ 2) * h)
  have hn8 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H5)) (hn7)
  refine ⟨⟨H6, hp1.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))), H6, hp2.1⟩,
      hn4⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.arccos ic H6 hn5 rfl, fun _ => hn8,
      fun _ => FunctionHasDerivativeAt.arccos ic H6 hn5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (-(a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2) - I.fn .arccos (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n + 4 * b * c + 2 * b * d * n
      * x ^ 2 + 2 * b * d * x ^ 2)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (n + 1) * (2
      * c + d * x ^ 2))) (show I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2
      * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H6))))
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n
      * (a + I.fn .arccos (c + d * x ^ 2) * b))) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n
      * (a + I.fn .arccos (c + d * x ^ 2) * b)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hq1 ?_
  have hn9 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn10 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn11 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn9)) (hn10)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))) hn11)
  have hn12 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn13 : n + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn14 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.fn .arccos (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  generalize eD3 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D3 at *
  generalize eD4 : 2 * c + d * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.heads rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

end OSR.Rubi
