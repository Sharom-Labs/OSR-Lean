module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralProductCutInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProductCuts
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-! # Integral powers of a product of two bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The product base has an integral power, so no cut is needed. -/
def rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct : CalculusRule :=
  { rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct"
    conditions := .int (.var "q") :: rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct.heads : List HeadSemantics := rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct.heads rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct.heads, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct] at hc hF ⊢
  slope_values [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1, env
      "e2" = e2, env "f" = f, env "n" = n, env "n2" = n2, env "non2" = non2, env "p" = p, env "q" =
      q at *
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

theorem rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct_instance :
    IntegralCombinedProductInstance rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting.offCutComplex.head! "e2" := by
  refine ⟨?_, ?_, ?_⟩
  · combined_product_values [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting]
  · have h₀ : ∀ᶠ t : ℂ in 𝓝 2, t ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have h₁ : ∀ᶠ t : ℂ in 𝓝 2, 1 + t ≠ 0 :=
      (show Continuous fun t : ℂ => 1 + t by fun_prop).continuousAt.eventually_ne (by norm_num)
    have h₂ : ∀ᶠ t : ℂ in 𝓝 2, 1 + -t ≠ 0 :=
      (show Continuous fun t : ℂ => 1 + -t by fun_prop).continuousAt.eventually_ne (by norm_num)
    have h₃ : ∀ᶠ t : ℂ in 𝓝 2, 1 + t ^ 2 + t ^ 4 ≠ 0 :=
      (show Continuous fun t : ℂ => 1 + t ^ 2 + t ^ 4 by fun_prop).continuousAt.eventually_ne (by norm_num)
    filter_upwards [h₀, h₁, h₂, h₃] with t h₀ h₁ h₂ h₃
    combined_product_values [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · combined_product_values [rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewritingIntegralCombinedProduct, rubi01_02_03_04Rule116XPowerTimesTwoBinomialPowersTimesTrinomialPowerRewriting]

end OSR.Rubi
