module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedConjugateFactors
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralNormalizedFactors
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section
noncomputable section

/-! # Removing the cuts of normalized affine factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integral quadratic order removes the affine-factor cuts. -/
def rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected with
    id := "integration.rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.heads

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder.heads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder.heads, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨hp, q1, q2, ⟨_, j, rfl⟩, d0, e0, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have eQ : a + b * x + c * x ^ 2 = d * (1 + e * x * d⁻¹) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination -x * q1
  have el : d + e * x = d * (1 + e * x * d⁻¹) := by field_simp
  have y1 := L.normalized_power_defined J d0 q2 h1 el
  obtain ⟨y2, z1⟩ := L.factor_powers_defined_of_int hp h2 (eQ.trans (mul_assoc _ _ _))
  obtain ⟨g1, g2⟩ := L.take_constant (p := m) q2 el h1 y1
  have Q0 := L.pow.ne_zero _ _ h2
  have Y0 := L.pow.ne_zero _ _ y2
  have Z0 := L.pow.ne_zero _ _ z1
  have cc : ∀ {u : ℂ}, P.powDefined u p → P.powDefined u (p + -1 * (j : ℂ)) ∧
      P.pow u p = P.pow u (p + -1 * (j : ℂ)) * u ^ j := fun {u} h => by
    have u0 := L.pow.ne_zero _ _ h
    obtain ⟨g, w⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := u) (p := p) (q := p) 1 0 (-j)
      (p + -1 * (j : ℂ)) h h (by push_cast; ring)
    refine ⟨g, ?_⟩
    rw [w, zpow_one, zpow_zero, mul_one, zpow_neg, inv_mul_cancel_right₀ (zpow_ne_zero j u0)]
  obtain ⟨k1, w1⟩ := cc h2
  obtain ⟨k2, w2⟩ := cc y2
  obtain ⟨k3, w3⟩ := cc z1
  obtain ⟨k4, w4⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := d) (p := m) (q := m) 1 0 j (m + (j : ℂ)) g1 g1
    (by push_cast; ring)
  obtain ⟨k5, w5⟩ := L.alg.add (1 + e * x * d⁻¹) m p y1 y2
  have oh : a * d⁻¹ + c * e⁻¹ * x = a * d⁻¹ + c * x * e⁻¹ := by ring
  rw [oh]
  have n1 := L.alg.ne_zero _ _ k1
  have n2 := L.alg.ne_zero _ _ k2
  have n3 := L.alg.ne_zero _ _ k3
  refine ⟨by simp_all, by simp_all, ?_, ?_⟩
  · have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * (j : ℂ)) Y0 Z0 (z := (a + b * x + c * x ^ 2) * d⁻¹)
      (u' := e * d⁻¹) (v' := c * e⁻¹) (z' := (b + c * (2 * x)) * d⁻¹) (by rw [eQ]; field_simp) (by
        field_simp
        linear_combination -q1)
    have t : (b + c * (2 * x)) * d⁻¹ * ((a + b * x + c * x ^ 2) * d⁻¹)⁻¹ =
        (b + c * (2 * x)) * (a + b * x + c * x ^ 2)⁻¹ := by field_simp
    rw [t] at l
    linear_combination -l
  · rw [g2, w1, w5, w2, w3, w4, zpow_one, zpow_zero, mul_one, eQ, mul_zpow, mul_zpow, ← eQ]
    generalize P.pow (a + b * x + c * x ^ 2) (p + -1 * (j : ℂ)) = X1 at *
    generalize P.pow (1 + e * x * d⁻¹) (p + -1 * (j : ℂ)) = X2 at *
    generalize P.pow (a * d⁻¹ + c * x * e⁻¹) (p + -1 * (j : ℂ)) = X3 at *
    field_simp

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder.heads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder_holds_off_all_cuts

/-- Integral quadratic order removes the affine-factor cuts. -/
def rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder : CalculusRule :=
  { rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected with
    id := "integration.rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder.heads : List HeadSemantics := rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected.heads

theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder.heads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder_holds_off_all_cuts

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.offCutComplex[0]! (Function.update (Function.update integralXEnv "b" 0) "c" (-1)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.offCutComplex[1]! (Function.update (Function.update integralXEnv "b" 0) "c" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected.offCutComplex[0]! (Function.update (Function.update integralXEnv "b" 0) "c" (-1)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder, rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected.offCutComplex[1]! (Function.update (Function.update integralXEnv "b" 0) "c" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrectedIntegralAffineOrder, rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
