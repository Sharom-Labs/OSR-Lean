module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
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
def rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_03_03Rule063ThreeBinomialPowersRewriting with
    id := "integration.rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_03_03Rule063ThreeBinomialPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_03_03Rule063ThreeBinomialPowersRewriting.heads

theorem rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct.heads rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct.heads, rubi01_02_03_03Rule063ThreeBinomialPowersRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_03_03Rule063ThreeBinomialPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q, env "r" = r at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc.2
  obtain rfl : (2 * n) = n2 := q1.symm
  have hx : (PowerExtension.complexWithHeads E).powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : (PowerExtension.complexWithHeads E).pow x (2 * n + -1) = (PowerExtension.complexWithHeads E).pow x n * (PowerExtension.complexWithHeads E).pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (PowerExtension.complexWithHeads E).pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * (PowerExtension.complexWithHeads E).pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at ⊢
  have h1 : (PowerExtension.complexWithHeads E).powDefined (a + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) p := by grind
  have e0 : (a + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) = (1) * (((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) *
      (((a * (d)⁻¹) + ((c * (PowerExtension.complexWithHeads E).pow (x) (n)) * (e)⁻¹)))) := by grind
  obtain ⟨h2, h3⟩ := L.factor_powers_defined_of_int ho h1 e0
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show (PowerExtension.complexWithHeads E).pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * ((2 * n) * (PowerExtension.complexWithHeads E).pow x ((2 * n) + -1))))
      (v' := (e * (n * (PowerExtension.complexWithHeads E).pow x (n + -1)))) (w' := ((c * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))) * (e)⁻¹)) u0 v0 w0
      e0 (by
    simp only [x2, hx2]
    generalize (PowerExtension.complexWithHeads E).pow x n = y, (PowerExtension.complexWithHeads E).pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow ((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) (q)) *
      ((PowerExtension.complexWithHeads E).pow ((f + (g * (PowerExtension.complexWithHeads E).pow (x) (n)))) (r)) * h5

/-- The product base has an integral power, so no cut is needed. -/
def rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct.heads rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct.heads, rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q, env "r" = r at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc.2
  obtain rfl : (2 * n) = n2 := q1.symm
  have hx : (PowerExtension.complexWithHeads E).powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : (PowerExtension.complexWithHeads E).pow x (2 * n + -1) = (PowerExtension.complexWithHeads E).pow x n * (PowerExtension.complexWithHeads E).pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (PowerExtension.complexWithHeads E).pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * (PowerExtension.complexWithHeads E).pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at ⊢
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * (PowerExtension.complexWithHeads E).pow (x) (n))) + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) p := by grind
  have e0 : ((a + (b * (PowerExtension.complexWithHeads E).pow (x) (n))) + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) = (1) *
      (((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) * (((a * (d)⁻¹) + ((c * (PowerExtension.complexWithHeads E).pow (x) (n)) * (e)⁻¹)))) := by grind
  obtain ⟨h2, h3⟩ := L.factor_powers_defined_of_int ho h1 e0
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show (PowerExtension.complexWithHeads E).pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))) +
      (c * ((2 * n) * (PowerExtension.complexWithHeads E).pow x ((2 * n) + -1))))) (v' := (e * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))))
      (w' := ((c * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))) * (e)⁻¹)) u0 v0 w0 e0 (by
    simp only [x2, hx2]
    generalize (PowerExtension.complexWithHeads E).pow x n = y, (PowerExtension.complexWithHeads E).pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow ((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) (q)) *
      ((PowerExtension.complexWithHeads E).pow ((f + (g * (PowerExtension.complexWithHeads E).pow (x) (n)))) (r)) * h5

/-- The product base has an integral power, so no cut is needed. -/
def rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct.heads rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct.heads, rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2"
      = n2, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc.2
  obtain rfl : (2 * n) = n2 := q1.symm
  have hx : (PowerExtension.complexWithHeads E).powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : (PowerExtension.complexWithHeads E).pow x (2 * n + -1) = (PowerExtension.complexWithHeads E).pow x n * (PowerExtension.complexWithHeads E).pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (PowerExtension.complexWithHeads E).pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * (PowerExtension.complexWithHeads E).pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at ⊢
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * (PowerExtension.complexWithHeads E).pow (x) (n))) + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) p := by grind
  have e0 : ((a + (b * (PowerExtension.complexWithHeads E).pow (x) (n))) + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) = (1) *
      (((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) * (((a * (d)⁻¹) + ((c * (PowerExtension.complexWithHeads E).pow (x) (n)) * (e)⁻¹)))) := by grind
  obtain ⟨h2, h3⟩ := L.factor_powers_defined_of_int ho h1 e0
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show (PowerExtension.complexWithHeads E).pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := ((b * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))) +
      (c * ((2 * n) * (PowerExtension.complexWithHeads E).pow x ((2 * n) + -1))))) (v' := (e * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))))
      (w' := ((c * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))) * (e)⁻¹)) u0 v0 w0 e0 (by
    simp only [x2, hx2]
    generalize (PowerExtension.complexWithHeads E).pow x n = y, (PowerExtension.complexWithHeads E).pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow ((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) (q)) * h5

/-- The product base has an integral power, so no cut is needed. -/
def rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewriting.heads

theorem rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct.heads rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct.heads, rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  have ho := hc.1
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc.2
  obtain rfl : (2 * n) = n2 := q1.symm
  have hx : (PowerExtension.complexWithHeads E).powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : (PowerExtension.complexWithHeads E).pow x (2 * n + -1) = (PowerExtension.complexWithHeads E).pow x n * (PowerExtension.complexWithHeads E).pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * (PowerExtension.complexWithHeads E).pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * (PowerExtension.complexWithHeads E).pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at ⊢
  have h1 : (PowerExtension.complexWithHeads E).powDefined (a + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) p := by grind
  have e0 : (a + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) = (1) * (((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) *
      (((a * (d)⁻¹) + ((c * (PowerExtension.complexWithHeads E).pow (x) (n)) * (e)⁻¹)))) := by grind
  obtain ⟨h2, h3⟩ := L.factor_powers_defined_of_int ho h1 e0
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show (PowerExtension.complexWithHeads E).pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * ((2 * n) * (PowerExtension.complexWithHeads E).pow x ((2 * n) + -1))))
      (v' := (e * (n * (PowerExtension.complexWithHeads E).pow x (n + -1)))) (w' := ((c * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))) * (e)⁻¹)) u0 v0 w0
      e0 (by
    simp only [x2, hx2]
    generalize (PowerExtension.complexWithHeads E).pow x n = y, (PowerExtension.complexWithHeads E).pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow ((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) (q)) * h5

theorem rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct rubi01_02_03_03Rule063ThreeBinomialPowersRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct, rubi01_02_03_03Rule063ThreeBinomialPowersRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 2 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct, rubi01_02_03_03Rule063ThreeBinomialPowersRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_03_03Rule063ThreeBinomialPowersRewritingIntegralFactoredProduct, rubi01_02_03_03Rule063ThreeBinomialPowersRewriting]

theorem rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 2 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_03_03Rule062TwoBinomialPowersTimesTrinomialPowerRewriting]

theorem rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 2 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewritingIntegralFactoredProduct, rubi01_02_03_03Version4_16Rule013BinomialPowerTimesTrinomialPowerRewriting]

theorem rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct_instance : IntegralFactoredProductInstance rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · factored_product_values [rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct, rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewriting]
  · filter_upwards [eventually_ne_zero_factored_product_bases 2 (by decide)] with t ht
    norm_num at ht
    factored_product_values [rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct, rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hTwo : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    have hFour : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
    grind
  · factored_product_values [rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewritingIntegralFactoredProduct, rubi01_02_03_03Version4_16Rule014TwoBinomialPowersRewriting]

end OSR.Rubi
