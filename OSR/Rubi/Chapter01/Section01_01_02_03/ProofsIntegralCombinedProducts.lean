module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedLocallyConstantFactor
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
def rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct : CalculusRule :=
  { rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting with
    id := "integration.rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct"
    conditions := .int (.var "p") :: rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct.heads : List HeadSemantics := rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.heads

theorem rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct.heads rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct.heads, rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct] at hc hF ⊢
  slope_values [rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc.2
  have h1 : (PowerExtension.complexWithHeads E).powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : (PowerExtension.complexWithHeads E).powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  have hz := L.mul_pow_defined_of_int ho h1 h2 e0
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) (u' := (b * (2 * x ^ 1 * 1))) (v' := (d * (2 * x ^ 1 * 1)))
    (z' := ((b * d) * (4 * x ^ 3 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct_instance :
    IntegralCombinedProductInstance rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.offCutComplex.head! "d" := by
  apply integral_combined_product_instance_of_defined (by analytic_power_expression)
  all_goals combined_product_values [rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewritingIntegralCombinedProduct, rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting]
  exact ⟨3, by norm_num⟩

end OSR.Rubi
