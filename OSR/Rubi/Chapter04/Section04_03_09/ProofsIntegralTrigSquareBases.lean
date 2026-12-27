module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_09.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralSquaredBase
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Perfect-square trigonometric bases at half-integral orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At half-integral order, the completed square introduces no slit test. -/
def rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder : CalculusRule :=
  { rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting with
    id := "integration.rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder"
    offCutComplex := []
    conditions := [.int (.app2 .mul (.int 2) (.var "p")),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder.heads rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨hi, q1, q2, q3⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hd : I.tanDefined (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.tan L.fn hd rfl
  have hx : P.powDefined (I.tan ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.tan ((d + (e * x)))) (2 * n + -1) = P.pow (I.tan ((d + (e * x)))) n * P.pow
      (I.tan ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) p := by
    grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) ^ 2 := by grind
  have hz0 := L.squared_base_pow_defined hi h1 (mul_ne_zero (by norm_num) (by assumption)) e0
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) +
      (c * P.pow (I.tan ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.tan ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.tan ((d + (e * x)))) (n))) + (c * P.pow (I.tan ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))) + (c *
      ((2 * n) * P.pow (I.tan ((d + (e * x)))) ((2 * n) + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1)))))) (w' :=
      ((2 * c) * (n * P.pow (I.tan ((d + (e * x)))) (n + -1) *
      ((1 + I.tan (d + (e * x)) ^ 2) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.tan ((d + (e * x)))) n = y, P.pow (I.tan ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.tan ((d + (e * x)))) (m)) * h5

noncomputable def integralTrigSquareSample017040309 (s : String) : ℂ :=
  if s = "d" then (Real.pi : ℂ) / 4 else if s = "a" then 9 else if s = "b" then -6 else if s = "n2" then 2 else 1

theorem rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder_instance :
    IntegralCutPointInstance rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting.offCutComplex.head! integralTrigSquareSample017040309 0 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewritingIntegralSquareOrder, rubi04_03_09Rule017TanPowerTimesPowerOfTrinomialInTanRewriting]
  all_goals norm_num [integralTrigSquareSample017040309, intValue?_eq_some_iff]
  all_goals try exact ⟨2, by norm_num⟩
  all_goals simp only [reciprocal_sample_cos, reciprocal_sample_sin, reciprocal_sample_tan,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  all_goals norm_num

end OSR.Rubi
