module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralProductCutInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProductCuts
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-! # Integral powers of a product of two bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The product base has an integral power, so no cut is needed. -/
def rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct : CalculusRule :=
  { rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct"
    conditions := .int (.var "p") :: rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct.heads : List HeadSemantics := rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads

theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct.heads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct.heads, rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct] at hc hF ⊢
  slope_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q, q2, ⟨i, hi⟩, hc⟩ := hc.2
  obtain ⟨h1', h2⟩ := hF
  have u0' := L.pow.ne_zero _ _ h1'
  have h1 : (PowerExtension.complexWithHeads E).powDefined (d + e * x) p := by
    obtain ⟨j, rfl⟩ := ho
    exact L.pow.int_defined _ j u0'
  have h6 := L.pow.pow_add_int (d + e * x) p (i - 1) u0'
  rw [show p + ((i - 1 : ℤ) : ℂ) = m by push_cast; linear_combination -hi] at h6
  have h7 : (PowerExtension.complexWithHeads E).powDefined (d + e * x) (m + -1 * p) ∧ (PowerExtension.complexWithHeads E).pow (d + e * x) (m + -1 * p) =
      (d + e * x) ^ (i - 1) := by
    rw [show m + -1 * p = ((i - 1 : ℤ) : ℂ) by push_cast; linear_combination hi]
    exact ⟨L.pow.int_defined _ _ u0', L.pow.pow_int _ _⟩
  have e0 : a * d + c * e * x ^ 3 = (d + e * x) * (a + b * x + c * x ^ 2) := by grind
  have hz := L.mul_pow_defined_of_int ho h1 h2 e0
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) u0 v0 e0 (show c * e * (3 * x ^ 2) = e *
      (a + b * x + c * x ^ 2) + (d + e * x) * (b + c * (2 * x ^ 1)) by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct_instance :
    IntegralCombinedProductInstance rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting.offCutComplex.head! "e" := by
  apply integral_combined_product_instance_of_defined (by analytic_power_expression)
  all_goals combined_product_values [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingIntegralCombinedProduct, rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting]
  exact ⟨3, by norm_num⟩

end OSR.Rubi
