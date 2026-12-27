module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralRescaledBaseInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral orders of affine and polynomial bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The integral order of the rescaled base removes its branch-cut restriction. -/
def rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder : CalculusRule :=
  { rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting with
    id := "integration.rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder"
    conditions := .int (.var "p") :: rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder.heads : List HeadSemantics := rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.heads

theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder.conditions rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder.body rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder.result rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder] at hc hF ⊢
  slope_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨horder, q1, q2⟩ := hc
  have k0 : (((-1) * b ^ 2) * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((-1) * b ^ 2) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * c) * ((b * x) + (c * (x) ^ 2))) * ((b) ^ 2)⁻¹) =
      (((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have h1 : P.powDefined ((b * x) + (c * (x) ^ 2)) p := by grind
  have hz0 := L.proportional_pow_defined_of_int horder h1 e0
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((b * x) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((b * x) + (c * (x) ^ 2))) (p) * (P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p))⁻¹ * P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p) = P.pow
      (((b * x) + (c * (x) ^ 2))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((((-1) * c) * ((b * 1) + (c * (2 * x ^ 1 * 1)))) * ((b) ^ 2)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (b) ^ 2 ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · linear_combination 1 * h5

theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder.heads rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder.heads, rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.heads], fun E _ => ?_⟩
  exact rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)

/-- The integral order of the rescaled base removes its branch-cut restriction. -/
def rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder : CalculusRule :=
  { rubi01_02_01_01Rule021QuadraticPowerRewriting with
    id := "integration.rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder"
    conditions := .int (.var "p") :: rubi01_02_01_01Rule021QuadraticPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder.heads : List HeadSemantics := rubi01_02_01_01Rule021QuadraticPowerRewriting.heads

theorem rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder.conditions rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder.body rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder.result rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder] at hc hF ⊢
  slope_values [rubi01_02_01_01Rule021QuadraticPowerRewriting] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨horder, q1, q2⟩ := hc
  have k0 : (((-1) * b ^ 2) * (c)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : c ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : ((-1) * b ^ 2) ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((b * x) + (c * (x) ^ 2)) = (((-1) * b ^ 2) * (c)⁻¹) *
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have o0 : ((((-1) * c) * ((b * x) + (c * (x) ^ 2))) * ((b) ^ 2)⁻¹) =
      (((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  have h1 : P.powDefined ((b * x) + (c * (x) ^ 2)) p := by grind
  have hz0 := L.proportional_pow_defined_of_int horder h1 e0
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((b * x) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow (((b * x) + (c * (x) ^ 2))) (p) * (P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p))⁻¹ * P.pow
      ((((((-1) * c) * x) * (b)⁻¹) + ((((-1) * (c) ^ 2) * (x) ^ 2) * ((b) ^ 2)⁻¹))) (p) = P.pow
      (((b * x) + (c * (x) ^ 2))) (p) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((((-1) * c) * ((b * 1) + (c * (2 * x ^ 1 * 1)))) * ((b) ^ 2)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  have n0 : (b) ^ 2 ≠ 0 := by
    first
      | (simp_all; done)
      | exact fun h => kn (by linear_combination h)
      | exact fun h => kn (by linear_combination -h)
  simp only [o0] at *
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination p * l
  · linear_combination 1 * h5

theorem rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder.heads rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder.heads, rubi01_02_01_01Rule021QuadraticPowerRewriting.heads], fun E _ => ?_⟩
  exact rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)

theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder_instance : IntegralRescaledBaseInstance rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting [] := by
  apply integral_rescaled_base_instance_of_defined (by analytic_power_expression)
  all_goals integral_rescaled_base_values [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingIntegralPolynomialOrder, rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting] <;> exact ⟨1, by norm_num⟩

theorem rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder_instance : IntegralRescaledBaseInstance rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder rubi01_02_01_01Rule021QuadraticPowerRewriting [] := by
  apply integral_rescaled_base_instance_of_defined (by analytic_power_expression)
  all_goals integral_rescaled_base_values [rubi01_02_01_01Rule021QuadraticPowerRewritingIntegralPolynomialOrder, rubi01_02_01_01Rule021QuadraticPowerRewriting] <;> exact ⟨1, by norm_num⟩

end OSR.Rubi
