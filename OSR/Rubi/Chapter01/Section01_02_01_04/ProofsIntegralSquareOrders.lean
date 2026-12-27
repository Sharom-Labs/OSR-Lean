module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedLocallyConstantFactor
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
def rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder.heads rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder.heads, rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "p" = p, env "q" =
      q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨⟨order, hn⟩, ⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (K := K) ⟨j, hj⟩ ⟨order, hn⟩ h1 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination ((PowerExtension.complexWithHeads E).pow ((d + (f * (x) ^ 2))) (q)) * h5

theorem rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder_instance : IntegralSquareInstance rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewriting.offCutComplex.head! (-2) := by
  apply integral_square_instance_of_defined (by analytic_power_expression)
  all_goals integral_square_values [rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewritingIntegralSquareOrder, rubi01_02_01_04Rule005QuadraticPowerTimesQuadraticBinomialPowerRewriting]

/-- At a half-integral order the new square base has an integral exponent. -/
def rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_01_04Rule004TwoQuadraticPowersRewriting with
    id := "integration.rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_01_04Rule004TwoQuadraticPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_01_04Rule004TwoQuadraticPowersRewriting.heads

theorem rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder.heads rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder.heads, rubi01_02_01_04Rule004TwoQuadraticPowersRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_01_04Rule004TwoQuadraticPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" =
      p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨⟨order, hn⟩, ⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((4 * c)) * ((a + (b * x)) + (c * (x) ^ 2)) = ((b + ((2 * c) * x))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (K := K) ⟨j, hj⟩ ⟨order, hn⟩ h1 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (w' := ((2 * c) * 1)) u0 w0 e0
      (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination ((PowerExtension.complexWithHeads E).pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) * h5

theorem rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder_instance : IntegralSquareInstance rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder rubi01_02_01_04Rule004TwoQuadraticPowersRewriting.offCutComplex.head! (-2) := by
  apply integral_square_instance_of_defined (by analytic_power_expression)
  all_goals integral_square_values [rubi01_02_01_04Rule004TwoQuadraticPowersRewritingIntegralSquareOrder, rubi01_02_01_04Rule004TwoQuadraticPowersRewriting]

end OSR.Rubi
