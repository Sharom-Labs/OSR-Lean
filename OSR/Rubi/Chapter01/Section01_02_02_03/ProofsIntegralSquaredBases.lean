module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralSquaredBase
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Perfect square bases at half-integral orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The linear base has integral order `2 * p`, so it needs no branch cut. -/
def rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.conditions rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.body rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.result rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  obtain ⟨hp, q1, q2, q3, q4⟩ := hc
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by grind
  have e0 : (e ^ 2 * c⁻¹) * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = ((d + (e * (x) ^ 2))) ^ 2 := by
      grind
  have hz0 := L.squared_base_pow_defined hp h1 (by grind) e0
  have u0 := L.pow.ne_zero _ _ h1
  have w0 := L.pow.ne_zero _ _ hz0
  have d4 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) p *
      (P.pow ((d + (e * (x) ^ 2))) (2 * p))⁻¹ * P.pow ((d + (e * (x) ^ 2))) (2 * p) = P.pow
      (((a + (b * (x) ^ 2)) + (c * (x) ^ 4))) p   := by
    rw [mul_assoc, inv_mul_cancel₀ d4, mul_one]
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (e * (2 * x ^ 1 * 1))) u0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) ((2 * p)) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination p * l
  · rw [g0']; linear_combination (P.pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.heads rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.heads, rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  exact rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)

theorem rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_instance : IntegralCutPointInstance rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex.head! integralQuarticEnv 2 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder, rubi01_02_02_03Version4_16Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] <;> exact ⟨1, by norm_num⟩

end OSR.Rubi
