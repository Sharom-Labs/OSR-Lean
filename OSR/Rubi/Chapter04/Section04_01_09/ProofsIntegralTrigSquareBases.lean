module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_09.StatedLocallyConstantFactor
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
def rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder : CalculusRule :=
  { rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting with
    id := "integration.rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder"
    offCutComplex := []
    conditions := [.int (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder.heads rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨hi, q1, q2⟩ := hc
  have h1 : P.powDefined ((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2)) n
      := by
    grind
  have e0 : (4 * c) * ((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2)) =
      ((b + ((2 * c) * I.cos ((d + (e * x)))))) ^ 2 := by grind
  have hz0 := L.squared_base_pow_defined hi h1 (mul_ne_zero (by norm_num) (by assumption)) e0
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2))) n *
      (P.pow ((b + ((2 * c) * I.cos ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.cos ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.cos ((d + (e * x))))) + (c * (I.cos ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (-I.sin (d + (e * x)) * (e * 1))) +
      (c * (2 * I.cos ((d + (e * x))) ^ 1 * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (-I.sin (d + (e * x)) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.cos ((d + (e * x)))))) * h5

noncomputable def integralTrigSquareSample048040109 (s : String) : ℂ :=
  if s = "d" then (Real.pi : ℂ) / 4 else if s = "a" then 9 else if s = "b" then -6 else if s = "n2" then 2 else 1

theorem rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder_instance :
    IntegralCutPointInstance rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting.offCutComplex.head! integralTrigSquareSample048040109 0 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewritingIntegralSquareOrder, rubi04_01_09Rule048LinearInCosTimesPowerOfQuadraticInCosRewriting]
  all_goals norm_num [integralTrigSquareSample048040109, intValue?_eq_some_iff]
  all_goals try exact ⟨2, by norm_num⟩
  all_goals simp only [reciprocal_sample_cos, reciprocal_sample_sin, reciprocal_sample_tan,
    Complex.div_ofNat_re, pow_two, Complex.mul_re, Complex.div_ofNat_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  all_goals norm_num
  all_goals have ⟨hp, hb⟩ := sample_trig_root_bounds
  all_goals have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  all_goals first | linarith | (apply Or.inl; nlinarith [sq_nonneg (Real.sqrt 2 / 2)])

/-- At half-integral order, the completed square introduces no slit test. -/
def rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder : CalculusRule :=
  { rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting with
    id := "integration.rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder"
    offCutComplex := []
    conditions := [.int (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder.heads rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "n" = n at *
  obtain ⟨hi, q1, q2⟩ := hc
  have h1 : P.powDefined ((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2)) n
      := by
    grind
  have e0 : (4 * c) * ((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2)) =
      ((b + ((2 * c) * I.sin ((d + (e * x)))))) ^ 2 := by grind
  have hz0 := L.squared_base_pow_defined hi h1 (mul_ne_zero (by norm_num) (by assumption)) e0
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2))) n *
      (P.pow ((b + ((2 * c) * I.sin ((d + (e * x)))))) (2 * n))⁻¹ * P.pow
      ((b + ((2 * c) * I.sin ((d + (e * x)))))) (2 * n) = P.pow
      (((a + (b * I.sin ((d + (e * x))))) + (c * (I.sin ((d + (e * x)))) ^ 2))) n   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (I.cos (d + (e * x)) * (e * 1))) +
      (c * (2 * I.sin ((d + (e * x))) ^ 1 * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (I.cos (d + (e * x)) * (e * 1)))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination n * l
  · linear_combination ((A + (B * I.sin ((d + (e * x)))))) * h5

noncomputable def integralTrigSquareSample047040109 (s : String) : ℂ :=
  if s = "d" then (Real.pi : ℂ) / 4 else if s = "a" then 9 else if s = "b" then -6 else if s = "n2" then 2 else 1

theorem rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder_instance :
    IntegralCutPointInstance rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting.offCutComplex.head! integralTrigSquareSample047040109 0 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewritingIntegralSquareOrder, rubi04_01_09Rule047LinearInSinTimesPowerOfQuadraticInSinRewriting]
  all_goals norm_num [integralTrigSquareSample047040109, intValue?_eq_some_iff]
  all_goals try exact ⟨2, by norm_num⟩
  all_goals simp only [reciprocal_sample_cos, reciprocal_sample_sin, reciprocal_sample_tan,
    Complex.div_ofNat_re, pow_two, Complex.mul_re, Complex.div_ofNat_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  all_goals norm_num
  all_goals have ⟨hp, hb⟩ := sample_trig_root_bounds
  all_goals have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  all_goals first | linarith | (apply Or.inl; nlinarith [sq_nonneg (Real.sqrt 2 / 2)])

/-- At half-integral order, the completed square introduces no slit test. -/
def rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder : CalculusRule :=
  { rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting with
    id := "integration.rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder"
    offCutComplex := []
    conditions := [.int (.app2 .mul (.int 2) (.var "p")),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder.heads rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p at *
  obtain ⟨hi, q1, q2, q3⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hx : P.powDefined (I.cos ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.cos ((d + (e * x)))) (2 * n + -1) = P.pow (I.cos ((d + (e * x)))) n * P.pow
      (I.cos ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) p := by
    grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) ^ 2 := by grind
  have hz0 := L.squared_base_pow_defined hi h1 (mul_ne_zero (by norm_num) (by assumption)) e0
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) +
      (c * P.pow (I.cos ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.cos ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.cos ((d + (e * x)))) (n))) + (c * P.pow (I.cos ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.cos ((d + (e * x))))
      ((2 * n) + -1) * (-I.sin (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.cos ((d + (e * x)))) (n + -1) *
      (-I.sin (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.cos ((d + (e * x)))) n = y, P.pow (I.cos ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination (P.pow (I.sin ((d + (e * x)))) (m)) * h5

noncomputable def integralTrigSquareSample020040109 (s : String) : ℂ :=
  if s = "d" then (Real.pi : ℂ) / 4 else if s = "a" then 9 else if s = "b" then -6 else if s = "n2" then 2 else 1

theorem rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder_instance :
    IntegralCutPointInstance rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting.offCutComplex.head! integralTrigSquareSample020040109 0 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewritingIntegralSquareOrder, rubi04_01_09Rule020SinPowerTimesPowerOfTrinomialInCosRewriting]
  all_goals norm_num [integralTrigSquareSample020040109, intValue?_eq_some_iff]
  all_goals try exact ⟨2, by norm_num⟩
  all_goals simp only [reciprocal_sample_cos, reciprocal_sample_sin, reciprocal_sample_tan,
    Complex.div_ofNat_re, pow_two, Complex.mul_re, Complex.div_ofNat_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  all_goals norm_num
  all_goals have ⟨hp, hb⟩ := sample_trig_root_bounds
  all_goals have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  all_goals first | linarith | (apply Or.inl; nlinarith [sq_nonneg (Real.sqrt 2 / 2)])

/-- At half-integral order, the completed square introduces no slit test. -/
def rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder : CalculusRule :=
  { rubi04_01_09Rule003PowerOfTrinomialInSinRewriting with
    id := "integration.rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder"
    offCutComplex := []
    conditions := [.int (.app2 .mul (.int 2) (.var "p")),
    .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder.heads rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi04_01_09Rule003PowerOfTrinomialInSinRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨hi, q1, q2, q3⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hx : P.powDefined (I.sin ((d + (e * x)))) n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow (I.sin ((d + (e * x)))) (2 * n + -1) = P.pow (I.sin ((d + (e * x)))) n * P.pow
      (I.sin ((d + (e * x)))) (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : P.powDefined ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) p := by
    grind
  have e0 : (4 * c) * ((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n)))) = ((b +
      ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) ^ 2 := by grind
  have hz0 := L.squared_base_pow_defined hi h1 (mul_ne_zero (by norm_num) (by assumption)) e0
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) +
      (c * P.pow (I.sin ((d + (e * x)))) ((2 * n))))) p *
      (P.pow ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p))⁻¹ * P.pow
      ((b + ((2 * c) * P.pow (I.sin ((d + (e * x)))) (n)))) (2 * p) = P.pow
      (((a + (b * P.pow (I.sin ((d + (e * x)))) (n))) + (c * P.pow (I.sin ((d + (e * x))))
      ((2 * n))))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1)))) + (c * ((2 * n) * P.pow (I.sin ((d + (e * x))))
      ((2 * n) + -1) * (I.cos (d + (e * x)) * (e * 1))))))
      (w' := ((2 * c) * (n * P.pow (I.sin ((d + (e * x)))) (n + -1) *
      (I.cos (d + (e * x)) * (e * 1))))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize P.pow (I.sin ((d + (e * x)))) n = y, P.pow (I.sin ((d + (e * x)))) (n + -1) = y' at *
    clear * - q2 q3
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · linear_combination 1 * h5

noncomputable def integralTrigSquareSample003040109 (s : String) : ℂ :=
  if s = "d" then (Real.pi : ℂ) / 4 else if s = "a" then 9 else if s = "b" then -6 else if s = "n2" then 2 else 1

theorem rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder_instance :
    IntegralCutPointInstance rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder rubi04_01_09Rule003PowerOfTrinomialInSinRewriting.offCutComplex.head! integralTrigSquareSample003040109 0 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi04_01_09Rule003PowerOfTrinomialInSinRewritingIntegralSquareOrder, rubi04_01_09Rule003PowerOfTrinomialInSinRewriting]
  all_goals norm_num [integralTrigSquareSample003040109, intValue?_eq_some_iff]
  all_goals try exact ⟨2, by norm_num⟩
  all_goals simp only [reciprocal_sample_cos, reciprocal_sample_sin, reciprocal_sample_tan,
    Complex.div_ofNat_re, pow_two, Complex.mul_re, Complex.div_ofNat_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  all_goals norm_num
  all_goals have ⟨hp, hb⟩ := sample_trig_root_bounds
  all_goals have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  all_goals first | linarith | (apply Or.inl; nlinarith [sq_nonneg (Real.sqrt 2 / 2)])

end OSR.Rubi
