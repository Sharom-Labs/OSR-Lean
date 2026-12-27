module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules001To037
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = a + b x`. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction with
  id := "integration.rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m:13"
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1), .ne (.var "d") (.int 0)] }

noncomputable def rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.heads : List HeadSemantics := rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.conditions (undefinedAtZerosOf rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.body rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.excluded) rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.result
        rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b
      * I.fn .arccos (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b
      * I.fn .arccos (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b * I.fn .arccos (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))), H5, hp1.1⟩,
      mul_ne_zero (H3) (H4)⟩, fun _ => FunctionHasDerivativeAt.arccos ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FunctionHasDerivativeAt.arccos ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b * n * (-(a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2) - I.fn .arccos (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arccos (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H5))))
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))) hn7)
  have hx2 : a + b * I.fn .arccos (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arccos (c + d * x ^ 2) * b = a + b * I.fn .arccos (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccos (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.conditions (undefinedAtZerosOf rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.body rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.excluded) rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.result
        rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions]))
    (rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws L ic)

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.heads, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions.heads, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.conditions (undefinedAtZerosOf rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.body
        rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.excluded) rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.result rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, zero_div, add_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b
      * I.fn .arccos (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b
      * I.fn .arccos (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b * I.fn .arccos (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))), H5, hp1.1⟩,
      mul_ne_zero (H3) (H4)⟩, fun _ => FunctionHasDerivativeAt.arccos ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FunctionHasDerivativeAt.arccos ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b * n * (-(a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2) - I.fn .arccos (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arccos (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H5))))
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))) hn7)
  have hx2 : a + b * I.fn .arccos (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arccos (c + d * x ^ 2) * b = a + b * I.fn .arccos (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccos (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

end

end OSR.Rubi
