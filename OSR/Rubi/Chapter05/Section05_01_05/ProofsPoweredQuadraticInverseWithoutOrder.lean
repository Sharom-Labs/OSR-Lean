module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.LogInversePowerOrder
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfShiftInverseWeight

/-! # Inverse-function reductions with arbitrary powers of a quadratic weight. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Integer and sign tests do not enter the product rule. -/
def rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder : CalculusRule := { rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction with
  id := "integration.rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0), inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder.conditions rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder.body rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder.result rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder, rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hd, hn, hb, hc⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hV0 : 1 + -(c * x) ^ 2 ≠ 0 := by
    have ht := one_sub_sq_ne_zero_of_arcsin_linear ic (a := 0) (b := c) (x := x) (v := c * x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.2.1) hc (by ring)
    exact fun hz => ht (by linear_combination hz)
  have hV : I.rootDefined (1 + -(c * x) ^ 2) 2 :=
    Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H9)
  have hR : I.rootDefined (d + (-(c ^ 2 * d)) * x ^ 2) 2 :=
    rootDefined_of_positive_scale L S hd hV hV0 (by ring)
  obtain ⟨hPlus, hMinus, hDeriv⟩ := half_shift_inverse_weight L H8 hR
  obtain ⟨hRaise, hLower⟩ := raised_inverse_power L H10
  have hWeight := L.shift (e := m + -1 * 1) (r := P.pow (f + g * x) m * (f + g * x)⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp)
  have hWeight' : P.pow (f + g * x) (m + -1) = P.pow (f + g * x) m * (f + g * x)⁻¹ := by
    simpa only [mul_one] using hWeight.2
  have hxD := L.root_ne_zero (L.root_of_pos _ hd).1 (L.root_of_pos _ hd).2
  have hden := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hxD) hn
  simp only [hPlus.2, hMinus.2, hDeriv, hRaise.2, hLower, hWeight.2, hWeight']
  refine ⟨⟨⟨hWeight.1, H9, hRaise.1⟩, hMinus.1⟩, ⟨⟨⟨⟨⟨H7, hPlus.1⟩, H9, hRaise.1⟩, (L.root_of_pos _ hd).1,
      hden⟩, (L.root_of_pos _ hd).1, hden⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsin ic H9 (fun hz => hV0 (by linear_combination hz)) rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hScale : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c * x) ^ 2) 2 :=
    S.root_eq_mul_root_of_pos hd hV (by ring)
  have hxR := L.root_ne_zero hR (L.pow.ne_zero _ _ H8)
  have hxV := L.root_ne_zero hV hV0
  have hxA := L.pow.ne_zero _ _ H7
  have hsR := L.root_sq _ hR
  generalize P.pow (f + g * x) m = W at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) p = Q at *
  generalize I.fn .arcsin (c * x) = A at *
  generalize P.pow (a + b * A) n = U at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = J at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = K at *
  generalize I.root d 2 = D at *
  generalize hA : f + g * x = F at *
  generalize hN' : n + 1 = N at *
  field_simp
  subst hA hN'
  linear_combination (W * Q * U * m * g * (a + b * A) * K) * hsR +
    (W * Q * U * (f + g * x) * c * b * (n + 1) * J) * hScale

theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_real : rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder.HoldsForAllExponents .real := rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_complex : rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

/-- Integer and sign tests do not enter the product rule. -/
def rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder : CalculusRule := { rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction with
  id := "integration.rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder"
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "d") (.int 0), inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder.conditions rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder.body rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder.result rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder, rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hd, hn, hb, hc⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hV0 : 1 + -(c * x) ^ 2 ≠ 0 := by
    have ht := one_sub_sq_ne_zero_of_arccos_linear ic (a := 0) (b := c) (x := x) (v := c * x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.2.1) hc (by ring)
    exact fun hz => ht (by linear_combination hz)
  have hV : I.rootDefined (1 + -(c * x) ^ 2) 2 :=
    Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H9))
  have hR : I.rootDefined (d + (-(c ^ 2 * d)) * x ^ 2) 2 :=
    rootDefined_of_positive_scale L S hd hV hV0 (by ring)
  obtain ⟨hPlus, hMinus, hDeriv⟩ := half_shift_inverse_weight L H8 hR
  obtain ⟨hRaise, hLower⟩ := raised_inverse_power L H10
  have hWeight := L.shift (e := m + -1 * 1) (r := P.pow (f + g * x) m * (f + g * x)⁻¹) 1 (-1) H7 rfl
    (by push_cast; ring) (by simp)
  have hWeight' : P.pow (f + g * x) (m + -1) = P.pow (f + g * x) m * (f + g * x)⁻¹ := by
    simpa only [mul_one] using hWeight.2
  have hxD := L.root_ne_zero (L.root_of_pos _ hd).1 (L.root_of_pos _ hd).2
  have hden := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc) hxD) hn
  simp only [hPlus.2, hMinus.2, hDeriv, hRaise.2, hLower, hWeight.2, hWeight']
  refine ⟨⟨⟨hWeight.1, H9, hRaise.1⟩, hMinus.1⟩, ⟨⟨⟨⟨⟨H7, hPlus.1⟩, H9, hRaise.1⟩, (L.root_of_pos _ hd).1,
      hden⟩, (L.root_of_pos _ hd).1, hden⟩, ⟨fun _ => FunctionHasDerivativeAt.arccos ic H9 (fun hz => hV0 (by linear_combination hz)) rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hScale : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = I.root d 2 * I.root (1 + -(c * x) ^ 2) 2 :=
    S.root_eq_mul_root_of_pos hd hV (by ring)
  have hxR := L.root_ne_zero hR (L.pow.ne_zero _ _ H8)
  have hxV := L.root_ne_zero hV hV0
  have hxA := L.pow.ne_zero _ _ H7
  have hsR := L.root_sq _ hR
  generalize P.pow (f + g * x) m = W at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) p = Q at *
  generalize I.fn .arccos (c * x) = A at *
  generalize P.pow (a + b * A) n = U at *
  generalize I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = J at *
  generalize I.root (1 + -(c * x) ^ 2) 2 = K at *
  generalize I.root d 2 = D at *
  generalize hA : f + g * x = F at *
  generalize hN' : n + 1 = N at *
  field_simp
  subst hA hN'
  linear_combination -(W * Q * U * m * g * (a + b * A) * K) * hsR +
    (W * Q * U * (f + g * x) * c * b * (n + 1) * J) * hScale

theorem rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder_holds_real : rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder.HoldsForAllExponents .real := rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder_holds_complex : rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

/-- Both the quadratic and affine weights can have exponent zero. -/
theorem rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder_instance :
    let env := Function.update (Function.update (logInverseSampleEnv .arccos) "m" 0) "p" 0
    AllConditionsHold .real .real env rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder.body := by
  norm_num [rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionWithoutOrder, rubi05_01_05Rule032LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction, inversePowerOrderCondition,
    logInverseSampleEnv, logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

/-- Both the quadratic and affine weights can have exponent zero. -/
theorem rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder_instance :
    let env := Function.update (Function.update (logInverseSampleEnv .arcsin) "m" 0) "p" 0
    AllConditionsHold .real .real env rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder.body := by
  norm_num [rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionWithoutOrder, rubi05_01_05Rule031LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction, inversePowerOrderCondition,
    logInverseSampleEnv, logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

end OSR.Rubi
