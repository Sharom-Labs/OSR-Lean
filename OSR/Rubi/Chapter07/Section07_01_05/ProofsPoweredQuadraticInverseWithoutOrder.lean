module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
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
def rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder : CalculusRule := { rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction with
  id := "integration.rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "d") (.int 0), inversePowerOrderCondition, .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder.conditions rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder.body rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder.result rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder.integrals := by
  refine L.reduction_holds (derivative% rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder, rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction, inversePowerOrderCondition, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hd, hn, hb, hc⟩ := hc
  obtain rfl : e = c ^ 2 * d := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hV0 : 1 + (c * x) ^ 2 ≠ 0 := fun hz => (ic.arcsinh_root _ H9).2 hz
  have hV : I.rootDefined (1 + (c * x) ^ 2) 2 :=
    Eq.mp (congrArg (I.rootDefined · 2) (by ring)) ((ic.arcsinh_root _ H9).1)
  have hR : I.rootDefined (d + c ^ 2 * d * x ^ 2) 2 :=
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
      hden⟩, (L.root_of_pos _ hd).1, hden⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsinh ic H9 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hScale : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c * x) ^ 2) 2 :=
    S.root_eq_mul_root_of_pos hd hV (by ring)
  have hxR := L.root_ne_zero hR (L.pow.ne_zero _ _ H8)
  have hxV := L.root_ne_zero hV hV0
  have hxA := L.pow.ne_zero _ _ H7
  have hsR := L.root_sq _ hR
  generalize P.pow (f + g * x) m = W at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) p = Q at *
  generalize I.fn .arcsinh (c * x) = A at *
  generalize P.pow (a + b * A) n = U at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = J at *
  generalize I.root (1 + (c * x) ^ 2) 2 = K at *
  generalize I.root d 2 = D at *
  generalize hA : f + g * x = F at *
  generalize hN' : n + 1 = N at *
  field_simp
  subst hA hN'
  linear_combination (W * Q * U * m * g * (a + b * A) * K) * hsR +
    (W * Q * U * (f + g * x) * c * b * (n + 1) * J) * hScale

theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder_holds_real : rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder.HoldsForAllExponents .real := rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder_holds_complex : rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder_holds_of_laws InterpretationLaws.complex .complex .complex

/-- Both the quadratic and affine weights can have exponent zero. -/
theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder_instance :
    let env := Function.update (Function.update (logInverseSampleEnv .arcsinh) "m" 0) "p" 0
    AllConditionsHold .real .real env rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder.body := by
  norm_num [rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionWithoutOrder, rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction, inversePowerOrderCondition,
    logInverseSampleEnv, logInverseSamplePoint, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

end OSR.Rubi
