module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.LogInversePowerOrder
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfShiftInverseWeight

/-! # Arccosh reduction with arbitrary powers of two linear radicands. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The powers of the three linear factors add no order conditions. -/
def rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder : CalculusRule := { rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction with
  id := "integration.rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder"
  conditions := [
    .eq (.app2 .add (.var "e1") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d1"))) (.int 0),
    .eq (.app2 .add (.var "e2") (.app2 .mul (.var "c") (.var "d2"))) (.int 0),
    .gt (.var "d1") (.int 0), .gt (.int 0) (.var "d2"),
    inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder.conditions rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder.body rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder.result rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder, rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p,
      env "d2" = d2, env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, hd1, hd2, hn, hb, hc'⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hn8 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x) (v := c * x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.2.1) hc' (by ring)
  have hV1 := (hc.root _ H11).2.1
  have hV2 := (hc.root _ H11).1
  have hR1 : I.rootDefined (d1 + (c * d1) * x) 2 :=
    rootDefined_of_positive_scale L S hd1 hV1 (hc.root _ H11).2.2 (by ring)
  have hR2 : I.rootDefined (d2 + (-(c * d2)) * x) 2 :=
    rootDefined_of_positive_scale L S (S.neg_mul_pos _ _ hd1 hd2).1 hV2 hn8 (by ring)
  obtain ⟨hPlus1, hMinus1, hDeriv1⟩ := half_shift_inverse_weight L H9 hR1
  obtain ⟨hPlus2, hMinus2, hDeriv2⟩ := half_shift_inverse_weight L H10 hR2
  obtain ⟨hRaise, hLower⟩ := raised_inverse_power L H12
  have hWeight := L.shift (e := m + -1 * 1) (r := P.pow (f + g * x) m * (f + g * x)⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp)
  have hWeight' : P.pow (f + g * x) (m + -1) = P.pow (f + g * x) m * (f + g * x)⁻¹ := by
    simpa only [mul_one] using hWeight.2
  have hD : I.rootDefined (-1 * d1 * d2) 2 ∧ -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = -(d1 * d2) by ring]
    exact L.root_of_pos _ (S.neg_mul_pos _ _ hd1 hd2).2
  have hxD := L.root_ne_zero hD.1 hD.2
  have hden := mul_ne_zero (mul_ne_zero (mul_ne_zero hb hc') hxD) hn
  simp only [hPlus1.2, hMinus1.2, hDeriv1, hPlus2.2, hMinus2.2, hDeriv2, hRaise.2, hLower,
    hWeight.2, hWeight']
  refine ⟨⟨⟨hWeight.1, H11, hRaise.1⟩, hMinus1.1, hMinus2.1⟩,
    ⟨⟨⟨⟨⟨⟨H8, hPlus1.1⟩, hPlus2.1⟩, H11, hRaise.1⟩, hD.1, hden⟩, hD.1, hden⟩,
    ⟨fun _ => FunctionHasDerivativeAt.arccosh hc H11 hn8 rfl, fun h => absurd h (by decide)⟩,
    fun h => absurd h (by decide)⟩, ?_⟩
  have hxK := L.root_ne_zero hV1 (hc.root _ H11).2.2
  have hxM := L.root_ne_zero hV2 hn8
  have hScale : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 *
      I.root (d2 + (-(c * d2)) * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
    root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c * x) hd1 hd2
      hV1 hV2 hxK hxM (by ring) (by ring) (by ring) rfl rfl
  have hxJ := L.root_ne_zero hR1 (L.pow.ne_zero _ _ H9)
  have hxL := L.root_ne_zero hR2 (L.pow.ne_zero _ _ H10)
  have hxA := L.pow.ne_zero _ _ H8
  have hsJ := L.root_sq _ hR1
  have hsL := L.root_sq _ hR2
  generalize P.pow (f + g * x) m = W at *
  generalize P.pow (d1 + (c * d1) * x) p = Q at *
  generalize P.pow (d2 + (-(c * d2)) * x) p = T at *
  generalize I.fn .arccosh (c * x) = A at *
  generalize P.pow (a + b * A) n = U at *
  generalize I.root (d1 + (c * d1) * x) 2 = J at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = Z at *
  generalize I.root (1 + c * x) 2 = K at *
  generalize I.root (-1 + c * x) 2 = M at *
  generalize I.root (-1 * d1 * d2) 2 = E at *
  generalize hA : f + g * x = F at *
  generalize hN' : n + 1 = N at *
  field_simp at hScale
  field_simp
  subst hA hN'
  have hProd : J ^ 2 * Z ^ 2 = J * Z * M * K * E := by
    linear_combination -(J * Z) * hScale
  have hCancel : (m * g * J ^ 2 * 2 + (f + g * x) * (p * 2 + 1) * c * d1) * Z ^ 2 -
      (f + g * x) * J ^ 2 * (p * 2 + 1) * c * d2 =
      2 * d1 * d2 * (m * g - (p * 2 + 1) * c ^ 2 * f * x - g * c ^ 2 * x ^ 2 * (m + p * 2 + 1)) := by
    rw [hsJ, hsL]
    ring
  linear_combination (W * Q * T * U * (a + b * A) * M * K) * hCancel +
    (W * Q * T * U * (f + g * x) * 2 * c * b * (n + 1)) * hProd

theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_real : rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder.HoldsForAllExponents .real := rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_complex : rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

/-- The three weight exponents and the inverse-function order can be zero. -/
theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder_instance :
    let env := Function.update (Function.update (logInverseSampleEnv .arccosh) "m" 0) "p" 0
    AllConditionsHold .real .real env rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder.body := by
  norm_num [rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReductionWithoutOrder, rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction, inversePowerOrderCondition,
    logInverseSampleEnv, logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

end OSR.Rubi
