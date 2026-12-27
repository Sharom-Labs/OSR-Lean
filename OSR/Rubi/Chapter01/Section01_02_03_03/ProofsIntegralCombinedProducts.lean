module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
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
def rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct : CalculusRule :=
  { rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct"
    conditions := .int (.var "q") :: rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct.heads : List HeadSemantics := rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct.heads rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct.heads, rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct] at hc hF ⊢
  slope_values [rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1, env
      "e2" = e2, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [q] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc.2
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : (n * (2)⁻¹) = non2 := q2.symm
  have hx : (PowerExtension.complexWithHeads E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExtension.complexWithHeads E).powDefined (d1 + (e1 * (PowerExtension.complexWithHeads E).pow (x) ((n * (2)⁻¹)))) q := by grind
  have h2 : (PowerExtension.complexWithHeads E).powDefined (d2 + (e2 * (PowerExtension.complexWithHeads E).pow (x) ((n * (2)⁻¹)))) q := by grind
  have e0 : ((d1 * d2) + ((e1 * e2) * (PowerExtension.complexWithHeads E).pow (x) (n))) =
      (d1 + (e1 * (PowerExtension.complexWithHeads E).pow (x) ((n * (2)⁻¹)))) * (d2 + (e2 * (PowerExtension.complexWithHeads E).pow (x) ((n * (2)⁻¹)))) := by grind
  have hz := L.mul_pow_defined_of_int ho h1 h2 e0
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (q + -1 * K) (u' := (e1 * ((n * (2)⁻¹) * (PowerExtension.complexWithHeads E).pow x ((n * (2)⁻¹) + -1))))
      (v' := (e2 * ((n * (2)⁻¹) * (PowerExtension.complexWithHeads E).pow x ((n * (2)⁻¹) + -1))))
    (z' := ((e1 * e2) * (n * (PowerExtension.complexWithHeads E).pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct_instance :
    IntegralCombinedProductInstance rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting.offCutComplex.head! "e2" := by
  apply integral_combined_product_instance_of_defined (by analytic_power_expression)
  all_goals combined_product_values [rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct, rubi01_02_03_03Rule065TwoBinomialPowersTimesTrinomialPowerRewriting]
  exact ⟨3, by norm_num⟩

end OSR.Rubi
