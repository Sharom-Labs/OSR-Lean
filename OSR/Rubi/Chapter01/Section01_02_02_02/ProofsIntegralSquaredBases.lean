module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedLocallyConstantFactor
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
def rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.conditions rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.body rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.result rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨hp, ⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : P.powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by grind
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (a) * ((1 + (((2 * c) * (x) ^ 2) * (b)⁻¹))) ^ 2
      := by grind
  have ha : a ≠ 0 := by grind
  have hz0 := L.squared_base_pow_defined hp h1 (c := a⁻¹) (inv_ne_zero ha)
    (by rw [e0, ← mul_assoc, inv_mul_cancel₀ ha, one_mul])
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_scaled_pow_div_square_pow (K := K) hj h1 hz0 ha e0
  have l := logDeriv_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (((2 * c) * (2 * x ^ 1 * 1)) * (b)⁻¹)) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination (P.pow ((d * x)) (m)) * h5

theorem rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.heads rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.heads, rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  exact rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)

theorem rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_instance : IntegralCutPointInstance rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting.offCutComplex.head! integralQuarticEnv 2 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder, rubi01_02_02_02Version4_16Rule007XPowerTimesQuarticTrinomialPowerRewriting] <;> exact ⟨1, by norm_num⟩

end OSR.Rubi
