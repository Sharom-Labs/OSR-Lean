module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedLocallyConstantFactor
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
def rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "m") :: rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.heads

theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder.conditions rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder.body rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder.result rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨horder, q1, q2, q3⟩ := hc
  have k0 : (e * (g)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : g ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : e ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : (d + (e * x)) = (e * (g)⁻¹) * ((f + (g * x))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have h1 : P.powDefined (d + (e * x)) m := by grind
  have hz0 := L.proportional_pow_defined_of_int horder h1 e0
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d + (e * x)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((d + (e * x))) (m) * (P.pow ((f + (g * x))) (m))⁻¹ * P.pow ((f + (g * x))) (m) =
      P.pow ((d + (e * x))) (m) := by
    rw [mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (e * 1)) (v' := (g * 1)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add ((f + (g * x))) (m) (n) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination m * l
  · rw [g0']; linear_combination (P.pow ((f + (g * x))) (n)) *
      (P.pow (((a + (b * x)) + (c * (x) ^ 2))) (p)) * h5

theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder.heads rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder.heads, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.heads], fun E _ => ?_⟩
  exact rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)

theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder_instance : IntegralRescaledBaseInstance rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting ["f", "g"] := by
  apply integral_rescaled_base_instance_of_defined (by analytic_power_expression)
  all_goals integral_rescaled_base_values [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingIntegralAffineOrder, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] <;> exact ⟨1, by norm_num⟩

end OSR.Rubi
