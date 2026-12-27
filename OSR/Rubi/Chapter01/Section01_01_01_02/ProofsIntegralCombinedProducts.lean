module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedLocallyConstantFactor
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
def rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct : CalculusRule :=
  { rubi01_01_01_02Rule012TwoLinearPowersRewriting with
    id := "integration.rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct"
    conditions := .int (.var "m") :: rubi01_01_01_02Rule012TwoLinearPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct.heads : List HeadSemantics := rubi01_01_01_02Rule012TwoLinearPowersRewriting.heads

theorem rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct.heads rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct.heads, rubi01_01_01_02Rule012TwoLinearPowersRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct] at hc hF ⊢
  slope_values [rubi01_01_01_02Rule012TwoLinearPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [m] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc.2
  have h1 : (PowerExtension.complexWithHeads E).powDefined (a + (b * x)) m := by grind
  have h2 : (PowerExtension.complexWithHeads E).powDefined (c + (d * x)) m := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 2)) =
      (a + (b * x)) * (c + (d * x)) := by grind
  have hz := L.mul_pow_defined_of_int ho h1 h2 e0
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * K) (u' := (b * 1)) (v' := (d * 1))
    (z' := ((b * d) * (2 * x ^ 1 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct_instance :
    IntegralCombinedProductInstance rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct rubi01_01_01_02Rule012TwoLinearPowersRewriting.offCutComplex.head! "d" := by
  apply integral_combined_product_instance_of_defined (by analytic_power_expression)
  all_goals combined_product_values [rubi01_01_01_02Rule012TwoLinearPowersRewritingIntegralCombinedProduct, rubi01_01_01_02Rule012TwoLinearPowersRewriting]
  exact ⟨3, by norm_num⟩

end OSR.Rubi
