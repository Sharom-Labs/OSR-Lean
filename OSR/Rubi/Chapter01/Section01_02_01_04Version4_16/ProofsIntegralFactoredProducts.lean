module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedLocallyConstantFactor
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
def rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.heads

theorem rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct.heads rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct.heads, rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc.2
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at ⊢
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by grind
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (1) * (((d + (e * x))) *
      (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))) := by grind
  obtain ⟨h2, h3⟩ := L.factor_powers_defined_of_int ho h1 e0
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show (PowerExtension.complexWithHeads E).pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * 1) + (c * (2 * x ^ 1 * 1)))) (v' := (e * 1))
      (w' := ((c * 1) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * x))) (m) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow ((d + (e * x))) (m)) * ((PowerExtension.complexWithHeads E).pow ((f + (g * x))) (n)) * h5

/-- The product base has an integral power, so no cut is needed. -/
def rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct.heads rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct.heads, rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc.2
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by ring
  simp only [o0] at ⊢
  have h1 : (PowerExtension.complexWithHeads E).powDefined (a + (c * (x) ^ 2)) p := by grind
  have e0 : (a + (c * (x) ^ 2)) = (1) * (((d + (e * x))) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))) :=
      by grind
  obtain ⟨h2, h3⟩ := L.factor_powers_defined_of_int ho h1 e0
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show (PowerExtension.complexWithHeads E).pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * (2 * x ^ 1 * 1))) (v' := (e * 1))
      (w' := ((c * 1) * (e)⁻¹)) u0 v0 w0 e0 (by grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * x))) (m) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow ((d + (e * x))) (m)) * ((PowerExtension.complexWithHeads E).pow ((f + (g * x))) (n)) * h5

theorem rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct, rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 1 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct, rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewritingIntegralFactoredProduct, rubi01_02_01_04Version4_16Rule045TwoLinearPowersTimesQuadraticPowerRewriting]

theorem rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct, rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 1 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct, rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewritingIntegralFactoredProduct, rubi01_02_01_04Version4_16Rule046TwoLinearPowersTimesQuadraticBinomialPowerRewriting]

end OSR.Rubi
