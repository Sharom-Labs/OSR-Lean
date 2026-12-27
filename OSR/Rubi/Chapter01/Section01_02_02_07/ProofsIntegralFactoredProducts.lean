module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralFactoredProductInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralFactoredProducts
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of a product of two bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The product base has an integral power, so no cut is needed. -/
def rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct.heads rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct.heads, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" =
      q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc.2
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at ⊢
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by grind
  have e0 : ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (1) *
      (((d + (e * (x) ^ 2))) * (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  obtain ⟨h2, h3⟩ := L.factor_powers_defined_of_int ho h1 e0
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show (PowerExtension.complexWithHeads E).pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (v' := (e * (2 * x ^ 1 * 1))) (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Px" [x]) * ((PowerExtension.complexWithHeads E).pow ((d + (e * (x) ^ 2))) (q)) * h5

/-- The product base has an integral power, so no cut is needed. -/
def rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with
    id := "integration.rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads

theorem rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct.heads rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct.heads, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc.2
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (x) ^ 2)) = ((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)) := by
      ring
  simp only [o0] at ⊢
  have h1 : (PowerExtension.complexWithHeads E).powDefined (a + (c * (x) ^ 4)) p := by grind
  have e0 : (a + (c * (x) ^ 4)) = (1) * (((d + (e * (x) ^ 2))) *
      (((a * (d)⁻¹) + ((c * (x) ^ 2) * (e)⁻¹)))) := by grind
  obtain ⟨h2, h3⟩ := L.factor_powers_defined_of_int ho h1 e0
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show (PowerExtension.complexWithHeads E).pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * (4 * x ^ 3 * 1))) (v' := (e * (2 * x ^ 1 * 1)))
      (w' := ((c * (2 * x ^ 1 * 1)) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Px" [x]) * ((PowerExtension.complexWithHeads E).pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 2 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_07Version4_16Rule005PolynomialTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]

theorem rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 2 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_07Version4_16Rule006PolynomialTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]

end OSR.Rubi
