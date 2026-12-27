module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralSquareInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-! # Completed-square reductions at half-integral orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At a half-integral order the new square base has an integral exponent. -/
def rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting with
    id := "integration.rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.heads

theorem rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder.heads rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder.heads, rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" =
      f, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨⟨order, hn⟩, ⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (K := K) ⟨j, hj⟩ ⟨order, hn⟩ h1 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination ((PowerExtension.complexWithHeads E).pow ((d + (f * (x) ^ 2))) (q)) * ((A + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder_instance : IntegralSquareInstance rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting.offCutComplex.head! (-2) := by
  apply integral_square_instance_of_defined (by analytic_power_expression)
  all_goals integral_square_values [rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewritingIntegralSquareOrder, rubi01_02_01_07Version4_16Rule008QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialRewriting]

/-- At a half-integral order the new square base has an integral exponent. -/
def rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting with
    id := "integration.rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.heads

theorem rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder.heads rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder.heads, rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "f" = f, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨⟨order, hn⟩, ⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (K := K) ⟨j, hj⟩ ⟨order, hn⟩ h1 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination ((PowerExtension.complexWithHeads E).pow ((d + (f * (x) ^ 2))) (q)) * (((A + (B * x)) + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder_instance : IntegralSquareInstance rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting.offCutComplex.head! (-2) := by
  apply integral_square_instance_of_defined (by analytic_power_expression)
  all_goals integral_square_values [rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewritingIntegralSquareOrder, rubi01_02_01_07Version4_16Rule007QuadraticPowerTimesQuadraticBinomialPowerTimesQuadraticRewriting]

/-- At a half-integral order the new square base has an integral exponent. -/
def rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting with
    id := "integration.rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.heads

theorem rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder.heads rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder.heads, rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨⟨order, hn⟩, ⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (K := K) ⟨j, hj⟩ ⟨order, hn⟩ h1 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination ((PowerExtension.complexWithHeads E).pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      (((A + (B * x)) + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder_instance : IntegralSquareInstance rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting.offCutComplex.head! (-2) := by
  apply integral_square_instance_of_defined (by analytic_power_expression)
  all_goals integral_square_values [rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewritingIntegralSquareOrder, rubi01_02_01_07Version4_16Rule005TwoQuadraticPowersTimesQuadraticRewriting]

/-- At a half-integral order the new square base has an integral exponent. -/
def rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting with
    id := "integration.rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads

theorem rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder.heads rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder.heads, rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨⟨order, hn⟩, ⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (K := K) ⟨j, hj⟩ ⟨order, hn⟩ h1 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination ((PowerExtension.complexWithHeads E).pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) * ((A + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder_instance : IntegralSquareInstance rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting.offCutComplex.head! (-2) := by
  apply integral_square_instance_of_defined (by analytic_power_expression)
  all_goals integral_square_values [rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralSquareOrder, rubi01_02_01_07Version4_16Rule006TwoQuadraticPowersTimesQuadraticBinomialRewriting]

end OSR.Rubi
