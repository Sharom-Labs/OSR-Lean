module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.LogInversePowerOrder
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

/-! # Integration by parts with square-root weights and unrestricted orders. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The square-root weighting introduces no order test beyond `n + 1 ≠ 0`. -/
def rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder : CalculusRule := { rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction with
  id := "integration.rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder"
  conditions := [
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0),
    inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder.conditions rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder.body rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder.result rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder, rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, Hg1, hOrder, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  obtain ⟨hp3, hp5⟩ := raised_inverse_power L H9
  have hWeight := L.shift (e := m + -1 * 1) (r := P.pow (f + g * x) m * (f + g * x)⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp)
  have hWeight' : P.pow (f + g * x) (m + -1) = P.pow (f + g * x) m * (f + g * x)⁻¹ := by
    simpa only [mul_one] using hWeight.2
  simp only [hp3.2, hp5, hWeight.2, hWeight']
  have hn2 : n + 1 ≠ 0 := hOrder
  have hn3 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.2.1) H5 (by ring)
  refine ⟨⟨hWeight.1, H8, hp3.1⟩, ⟨⟨⟨⟨H6, H8, hp3.1⟩, (L.root_of_pos _ Hg1).1, hn3⟩,
      (L.root_of_pos _ Hg1).1, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H8 hn4 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H8))) (by ring)
  refine eq_of_eq_add_mul_sub (-(P.pow (a + b * I.fn .arcsin (c * x)) n * P.pow (f + g * x) m)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H8)))
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arcsin (c * x)) n * P.pow (f + g * x) m
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg1).1)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c * x)) n * P.pow (f + g * x) m * (c * x - 1)
      * (c * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H8)) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize P.pow (a + b * X1) n = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_real : rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder.HoldsForAllExponents .real := rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_off_all_cuts : rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder.HoldsOffAllCuts .complex :=
    rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_complex : rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_off_all_cuts

/-- The list transcription has the same square-root formula. -/
def rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopyWithoutOrder : CalculusRule := { rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder with
  id := "integration.rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopyWithoutOrder"
  legacyId := rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.legacyId
  priority := rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.priority
  description := rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.description
  provenance := rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopy.provenance }

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopyWithoutOrder_holds_real : rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopyWithoutOrder.HoldsForAllExponents .real :=
  rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_real

theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopyWithoutOrder_holds_complex : rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopyWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_off_all_cuts

/-- The square-root weighting introduces no order test beyond `n + 1 ≠ 0`. -/
def rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder : CalculusRule := { rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction with
  id := "integration.rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder"
  conditions := [
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0),
    inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder.conditions rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder.body rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder.result rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder, rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, Hg1, hOrder, H4, H5⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  obtain ⟨hp3, hp5⟩ := raised_inverse_power L H9
  have hWeight := L.shift (e := m + -1 * 1) (r := P.pow (f + g * x) m * (f + g * x)⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp)
  have hWeight' : P.pow (f + g * x) (m + -1) = P.pow (f + g * x) m * (f + g * x)⁻¹ := by
    simpa only [mul_one] using hWeight.2
  simp only [hp3.2, hp5, hWeight.2, hWeight']
  have hn2 : n + 1 ≠ 0 := hOrder
  have hn3 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  have hn4 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.2.1) H5 (by ring)
  refine ⟨⟨hWeight.1, H8, hp3.1⟩, ⟨⟨⟨⟨H6, H8, hp3.1⟩, (L.root_of_pos _ Hg1).1, hn3⟩,
      (L.root_of_pos _ Hg1).1, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.arccos ic H8 hn4 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H8)))) (by ring)
  refine eq_of_eq_add_mul_sub (-(P.pow (a + b * I.fn .arccos (c * x)) n * P.pow (f + g * x) m)) hq2 ?_
  have hs1 := L.root_sq (1 + -(c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H8))))
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccos (c * x)) n * P.pow (f + g * x) m
      * I.root d 2)) / I.root (1 + -(c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg1).1)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arccos (c * x)) n * P.pow (f + g * x) m * (c * x - 1)
      * (c * x + 1)) / (I.root (1 + -(c * x) ^ 2) 2 * I.root d 2)) hs2 ?_
  have hn5 : c * x - 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) - 1) * h)
  have hn6 : c * x + 1 ≠ 0 := fun h => hn4 (by linear_combination (-(c * x) + 1) * h)
  have hn7 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H8))) hn7)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn8 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize P.pow (a + b * X1) n = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder_holds_real : rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder.HoldsForAllExponents .real := rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder_holds_complex : rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

/-- The original source has a value at these orders `m = n = 0`. -/
theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_instance :
    let env := Function.update (logInverseSampleEnv .arcsin) "m" 0
    AllConditionsHold .real .real env rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder.body := by
  norm_num [rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder, rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction, inversePowerOrderCondition, logInverseSampleEnv,
    logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Function.update]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

/-- The original source has a value at these orders `m = n = 0`. -/
theorem rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopyWithoutOrder_instance :
    let env := Function.update (logInverseSampleEnv .arcsin) "m" 0
    AllConditionsHold .real .real env rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopyWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionListCopyWithoutOrder.body := rubi05_01_05Rule027LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReductionWithoutOrder_instance

/-- The original source has a value at these orders `m = n = 0`. -/
theorem rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder_instance :
    let env := Function.update (logInverseSampleEnv .arccos) "m" 0
    AllConditionsHold .real .real env rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder.body := by
  norm_num [rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReductionWithoutOrder, rubi05_01_05Rule028LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, inversePowerOrderCondition, logInverseSampleEnv,
    logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Function.update]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

end OSR.Rubi
