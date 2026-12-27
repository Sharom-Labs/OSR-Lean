module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.LogInversePowerOrder
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale

/-! # An affine power times an inverse-function power, without order bounds. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The exponents are unrestricted except for the denominator `n + 1`. -/
def rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder : CalculusRule := { rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder"
  conditions := [
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0),
    inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.conditions rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.body rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.result rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder, rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg2, hOrder, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  obtain ⟨hp2, hp4⟩ := raised_inverse_power L H8
  have hWeight := L.pow.defined_add_neg_one H6
  have hShift := L.pow.pow_add_neg_one m (L.pow.ne_zero _ _ H6)
  have hShift' : P.pow (f + g * x) (m + -1 * 1) = P.pow (f + g * x) m * (f + g * x)⁻¹ := by
    simpa only [mul_one, div_eq_mul_inv] using hShift
  simp only [hp2.2, hp4, div_eq_mul_inv] at hShift ⊢
  simp only [hShift, hShift']
  have hn1 : n + 1 ≠ 0 := hOrder
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨(by simpa only [mul_one] using hWeight), H7, hp2.1⟩, ⟨⟨⟨⟨H6, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c * x)) n * P.pow (f + g * x) m) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H7)) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arcsin (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize P.pow (f + g * x) m = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_real : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.HoldsForAllExponents .real := rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_off_all_cuts : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.HoldsOffAllCuts .complex :=
    rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_complex : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_off_all_cuts

/-- The list transcription has the same formula, with the subtraction sign in its coefficient. -/
def rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder : CalculusRule := { rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder with
  id := "integration.rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder"
  legacyId := rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.legacyId
  priority := rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.priority
  description := rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.description
  provenance := rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.provenance }

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder_holds_real : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.HoldsForAllExponents .real :=
  rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_real

theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder_holds_complex : rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_holds_off_all_cuts

/-- The exponents are unrestricted except for the denominator `n + 1`. -/
def rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder : CalculusRule := { rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder"
  conditions := [
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0),
    inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.conditions rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.body rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.result rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder, rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Hg2, hOrder, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  obtain ⟨hp2, hp4⟩ := raised_inverse_power L H8
  have hWeight := L.pow.defined_add_neg_one H6
  have hShift := L.pow.pow_add_neg_one m (L.pow.ne_zero _ _ H6)
  have hShift' : P.pow (f + g * x) (m + -1 * 1) = P.pow (f + g * x) m * (f + g * x)⁻¹ := by
    simpa only [mul_one, div_eq_mul_inv] using hShift
  simp only [hp2.2, hp4, div_eq_mul_inv] at hShift ⊢
  simp only [hShift, hShift']
  have hn1 : n + 1 ≠ 0 := hOrder
  have hn2 : b * c * I.root d 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * (n + 1) = b * c * I.root d 2 * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn1)
  have hn3 : 1 - (c * x) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨(by simpa only [mul_one] using hWeight), H7, hp2.1⟩, ⟨⟨⟨⟨H6, H7, hp2.1⟩, (L.root_of_pos _ Hg2).1, hn2⟩,
      (L.root_of_pos _ Hg2).1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arccos ic H7 hn3 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq2 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H7)))) (by ring)
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arccos (c * x)) n * P.pow (f + g * x) m) / (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 * I.root (1 + -(c * x) ^ 2) 2
      * I.root d 2)) hq2 ?_
  have hn4 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) - 1) * h)
  have hn5 : c * x + 1 ≠ 0 := fun h => hn3 (by linear_combination (-(c * x) + 1) * h)
  have hn6 : 1 + -(c * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(c * x) ^ 2 = (-1) * (c * x - 1) * (c * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hx1 : I.root (1 + -(c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H7))) hn6)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn7 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arccos (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize P.pow (f + g * x) m = X3 at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = X4 at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = X5 at *
  generalize I.root d 2 = X6 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_real : rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.HoldsForAllExponents .real := rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_complex : rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

/-- The original source is defined at this point with `m = 0` and `n = -2`. -/
theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_instance :
    let env := Function.update (Function.update (logInverseSampleEnv .arcsin) "m" 0) "n" (-2)
    AllConditionsHold .real .real env rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder.body := by
  norm_num [rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder, rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction, inversePowerOrderCondition, logInverseSampleEnv,
    logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Function.update]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

/-- The original source is defined at this point with `m = 0` and `n = -2`. -/
theorem rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder_instance :
    let env := Function.update (Function.update (logInverseSampleEnv .arcsin) "m" 0) "n" (-2)
    AllConditionsHold .real .real env rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopyWithoutOrder.body := rubi05_01_05Rule033LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionWithoutOrder_instance

/-- The original source is defined at this point with `m = 0` and `n = -2`. -/
theorem rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder_instance :
    let env := Function.update (Function.update (logInverseSampleEnv .arccos) "m" 0) "n" (-2)
    AllConditionsHold .real .real env rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder.body := by
  norm_num [rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReductionWithoutOrder, rubi05_01_05Rule034LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction, inversePowerOrderCondition, logInverseSampleEnv,
    logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed,
    FieldInterpretation.real, PowerExtension.real, Function.update]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

end OSR.Rubi
