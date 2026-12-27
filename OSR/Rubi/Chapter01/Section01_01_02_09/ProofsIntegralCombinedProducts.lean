module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedLocallyConstantFactor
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
def rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct : CalculusRule :=
  { rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct"
    conditions := .int (.var "m") :: rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct.heads : List HeadSemantics := rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct.heads rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct.heads, rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct] at hc hF ⊢
  slope_values [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [m] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, hm, q, hc⟩ := hc.2
  subst hm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e0 : c * e + d * f * x ^ 2 = (c + d * x) * (e + f * x) := by grind
  have hz := L.mul_pow_defined_of_int ho h1 h2 e0
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) u0 v0 e0 (show d * f * (2 * x ^ 1) = d * (e + f * x) +
      (c + d * x) * f by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct_instance :
    IntegralCombinedProductInstance rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting.offCutComplex.head! "f" := by
  apply integral_combined_product_instance_of_defined (by analytic_power_expression)
  all_goals combined_product_values [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralCombinedProduct, rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting]
  exact ⟨3, by norm_num⟩

end OSR.Rubi
