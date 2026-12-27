module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralProportionalPowerInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of proportional quadratic bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The proportional base has an integral power, so no cut is needed. -/
def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower : CalculusRule :=
  { rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting with
    id := "integration.rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower"
    conditions := .int (.var "p") :: rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower.heads : List HeadSemantics := rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads

theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower.heads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower.heads, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower] at hc hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hc hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" =
      e, env "f" = f, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨hp, ⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have k0 : (a * (d)⁻¹ : ℂ) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : a ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have hz0 := L.proportional_pow_defined_of_int hp h1 e0
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((a + (b * x)) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have c0 : a ≠ 0 := by simp_all
  have c1 : d ≠ 0 := by simp_all
  have e1 : (d) * ((a + (b * x)) + (c * (x) ^ 2)) = (a) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (rw [e0]; field_simp)
  obtain ⟨d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_proportional_pow_ratio_mul_pow (K := K) hj h1 hz0 c0 c1 e1
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((e * 1) + (f * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add (((d + (e * x)) + (f * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      ((A + (C * (x) ^ 2))) * h5

/-- The proportional base has an integral power, so no cut is needed. -/
def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower : CalculusRule :=
  { rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting with
    id := "integration.rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower"
    conditions := .int (.var "p") :: rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower.heads : List HeadSemantics := rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.heads

theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower.heads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower.heads, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower] at hc hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" =
      d, env "e" = e, env "f" = f, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨hp, ⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have k0 : (a * (d)⁻¹ : ℂ) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : a ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have hz0 := L.proportional_pow_defined_of_int hp h1 e0
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((a + (b * x)) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have c0 : a ≠ 0 := by simp_all
  have c1 : d ≠ 0 := by simp_all
  have e1 : (d) * ((a + (b * x)) + (c * (x) ^ 2)) = (a) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (rw [e0]; field_simp)
  obtain ⟨d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_proportional_pow_ratio_mul_pow (K := K) hj h1 hz0 c0 c1 e1
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((e * 1) + (f * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add (((d + (e * x)) + (f * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination ((PowerExtension.complexWithHeads E).pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      (((A + (B * x)) + (C * (x) ^ 2))) * h5

theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower_instance : IntegralProportionalPowerInstance rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · proportional_power_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting]
  · filter_upwards [eventually_ne_zero_proportional_power_bases] with t ht
    norm_num at ht
    proportional_power_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    grind
  · proportional_power_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingIntegralProportionalPower, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting]

theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower_instance : IntegralProportionalPowerInstance rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting := by
  refine ⟨?_, ?_, ?_⟩
  · proportional_power_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting]
  · filter_upwards [eventually_ne_zero_proportional_power_bases] with t ht
    norm_num at ht
    proportional_power_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting]
    have hOne : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hThree : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
    grind
  · proportional_power_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingIntegralProportionalPower, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting]

end OSR.Rubi
