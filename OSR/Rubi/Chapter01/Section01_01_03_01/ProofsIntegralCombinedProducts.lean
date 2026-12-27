module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedLocallyConstantFactor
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
def rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct : CalculusRule :=
  { rubi01_01_03_01Rule052TwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct"
    conditions := .int (.var "p") :: rubi01_01_03_01Rule052TwoBinomialPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct.heads : List HeadSemantics := rubi01_01_03_01Rule052TwoBinomialPowersRewriting.heads

theorem rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct.heads rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct.heads, rubi01_01_03_01Rule052TwoBinomialPowersRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct] at hc hF ⊢
  slope_values [rubi01_01_03_01Rule052TwoBinomialPowersRewriting] at hc hF ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "n" = n, env "p" = p at
      *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3⟩ := hc.2
  have hx : (PowerExtension.complexWithHeads E).powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 := L.pow_sub_one (p := (2 * n)) x0
  have h1 : (PowerExtension.complexWithHeads E).powDefined (a1 + (b1 * (PowerExtension.complexWithHeads E).pow (x) (n))) p := by grind
  have h2 : (PowerExtension.complexWithHeads E).powDefined (a2 + (b2 * (PowerExtension.complexWithHeads E).pow (x) (n))) p := by grind
  have e0 : ((a1 * a2) + ((b1 * b2) * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) =
      (a1 + (b1 * (PowerExtension.complexWithHeads E).pow (x) (n))) * (a2 + (b2 * (PowerExtension.complexWithHeads E).pow (x) (n))) := by grind
  have hz := L.mul_pow_defined_of_int ho h1 h2 e0
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) (u' := (b1 * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))))
      (v' := (b2 * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))))
    (z' := ((b1 * b2) * ((2 * n) * (PowerExtension.complexWithHeads E).pow x ((2 * n) + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct_instance :
    IntegralCombinedProductInstance rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct rubi01_01_03_01Rule052TwoBinomialPowersRewriting.offCutComplex.head! "b2" := by
  apply integral_combined_product_instance_of_defined (by analytic_power_expression)
  all_goals combined_product_values [rubi01_01_03_01Rule052TwoBinomialPowersRewritingIntegralCombinedProduct, rubi01_01_03_01Rule052TwoBinomialPowersRewriting]
  exact ⟨3, by norm_num⟩

end OSR.Rubi
