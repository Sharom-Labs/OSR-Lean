module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedLocallyConstantFactor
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
def rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with
    id := "integration.rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads

theorem rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct.heads rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct.heads, rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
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
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow ((f * x)) (m)) * ((PowerExtension.complexWithHeads E).pow ((d + (e * (x) ^ 2))) (q)) * h5

/-- The product base has an integral power, so no cut is needed. -/
def rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct.heads rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct.heads, rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "p" = p, env "q" = q at *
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
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (x) ^ 2))) (q) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow ((f * x)) (m)) * ((PowerExtension.complexWithHeads E).pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 2 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_04Version4_16Rule014XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting]

theorem rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 2 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_02_04Version4_16Rule013XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]

end OSR.Rubi
