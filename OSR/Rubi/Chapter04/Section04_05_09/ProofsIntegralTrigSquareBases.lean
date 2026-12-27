module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_09.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralSquaredBase
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.TrigSquareCutInstances

@[expose] public section

/-! # Perfect-square trigonometric bases at half-integral orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At half-integral order, the completed square introduces no slit test. -/
def rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder : CalculusRule :=
  { rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting with
    id := "integration.rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder"
    offCutComplex := []
    conditions := [.int (.app2 .mul (.int 2) (.var "p")),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder.heads rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨hi, q1, q2, q3⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hd : I.fnDefined .sec (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.sec L.fn hd rfl
  have hx : P.powDefined (I.fn .sec ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .sec ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .sec ((d + (e * x)))) n *
      P.pow (I.fn .sec ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) p := by
    grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) ^ 2 := by grind
  have hz0 := L.squared_base_pow_defined hi h1 (mul_ne_zero (by norm_num) (by assumption)) e0
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n) + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .sec ((d + (e * x)))) n = y, P.pow (I.fn .sec ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.fn .sec ((d + (e * x)))) (m)) * h5

noncomputable def integralTrigSquareSample013040509 (s : String) : ℂ :=
  if s = "d" then (Real.pi : ℂ) / 4 else if s = "a" then 9 else if s = "b" then -6 else if s = "n2" then 2 else 1

theorem rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder_instance :
    IntegralCutPointInstance rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting.offCutComplex.head! integralTrigSquareSample013040509 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewritingIntegralSquareOrder, rubi04_05_09Rule013SecPowerTimesPowerOfTrinomialInSecRewriting]
  all_goals norm_num [integralTrigSquareSample013040509, intValue?_eq_some_iff, -Filter.eventually_and]
  all_goals try exact ⟨2, by norm_num⟩
  · simp only [← Filter.eventually_and]
    filter_upwards [reciprocal_trig_sample_near, sample_sec_square_near] with x ⟨_, hc, _, _, hs, _⟩ hp
    repeat' apply And.intro
    all_goals first | exact hc | exact Or.inr ⟨hs, 1, Int.cast_one.symm⟩ |
      exact Or.inr ⟨hs, 2, show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num⟩ |
      exact Or.inr ⟨hp, 1, Int.cast_one.symm⟩
  · rw [reciprocal_sample_sec_eq_sqrt]
    constructor
    · change 2 * Real.sqrt 2 ≤ 6
      linarith [sample_trig_root_bounds.2]
    · exact Complex.ofReal_im _

/-- At half-integral order, the completed square introduces no slit test. -/
def rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder : CalculusRule :=
  { rubi04_05_09Rule003PowerOfTrinomialInSecRewriting with
    id := "integration.rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder"
    offCutComplex := []
    conditions := [.int (.app2 .mul (.int 2) (.var "p")),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder.heads rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨hi, q1, q2, q3⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hd : I.fnDefined .sec (d + (e * x)) := by grind
  have hf := FunctionHasDerivativeAt.sec L.fn hd rfl
  have hx : P.powDefined (I.fn .sec ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.fn .sec ((d + (e * x)))) (2 * n + -1) = P.pow (I.fn .sec ((d + (e * x)))) n *
      P.pow (I.fn .sec ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) p := by
    grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n)))) =
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) ^ 2 := by grind
  have hz0 := L.squared_base_pow_defined hi h1 (mul_ne_zero (by norm_num) (by assumption)) e0
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.fn .sec ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.fn .sec ((d + (e * x)))) (n))) +
      (c * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1)))) +
      (c * ((2 * n) * P.pow (I.fn .sec ((d + (e * x)))) ((2 * n) + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.fn .sec ((d + (e * x)))) (n + -1) *
      ((I.fn .sec (d + (e * x)) * I.tan (d + (e * x))) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.fn .sec ((d + (e * x)))) n = y, P.pow (I.fn .sec ((d + (e * x)))) (n + -1) =
      y' at *
    clear * - q2 q3
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

noncomputable def integralTrigSquareSample003040509 (s : String) : ℂ :=
  if s = "d" then (Real.pi : ℂ) / 4 else if s = "a" then 9 else if s = "b" then -6 else if s = "n2" then 2 else 1

theorem rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder_instance :
    IntegralCutPointInstance rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder rubi04_05_09Rule003PowerOfTrinomialInSecRewriting.offCutComplex.head! integralTrigSquareSample003040509 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_09Rule003PowerOfTrinomialInSecRewritingIntegralSquareOrder, rubi04_05_09Rule003PowerOfTrinomialInSecRewriting]
  all_goals norm_num [integralTrigSquareSample003040509, intValue?_eq_some_iff, -Filter.eventually_and]
  all_goals try exact ⟨2, by norm_num⟩
  · simp only [← Filter.eventually_and]
    filter_upwards [reciprocal_trig_sample_near, sample_sec_square_near] with x ⟨_, hc, _, _, hs, _⟩ hp
    repeat' apply And.intro
    all_goals first | exact hc | exact Or.inr ⟨hs, 1, Int.cast_one.symm⟩ |
      exact Or.inr ⟨hs, 2, show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num⟩ |
      exact Or.inr ⟨hp, 1, Int.cast_one.symm⟩
  · rw [reciprocal_sample_sec_eq_sqrt]
    constructor
    · change 2 * Real.sqrt 2 ≤ 6
      linarith [sample_trig_root_bounds.2]
    · exact Complex.ofReal_im _

end OSR.Rubi
