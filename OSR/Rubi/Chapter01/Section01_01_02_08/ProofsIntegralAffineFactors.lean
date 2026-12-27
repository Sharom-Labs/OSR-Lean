module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralFactoredProducts
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # Removing cuts of affine factors at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The factors of the polynomial need no complex cuts at integral order. -/
def rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads, rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨hp, q1, q2, q3, q4, q5, q6, q7⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  obtain ⟨⟨hE, hN⟩, hT⟩ := hF
  have em : a * c⁻¹ + b * d⁻¹ * x = a * c⁻¹ + b * x * d⁻¹ := by ring
  rw [em]
  have ev : a + b * x ^ 2 = 1 * (c + d * x) * (a * c⁻¹ + b * x * d⁻¹) := by
    field_simp
    linear_combination -x * q2
  obtain ⟨hU, hV⟩ := L.factor_powers_defined_of_int hp hT (ev.trans (mul_assoc _ _ _))
  have t0 := L.pow.ne_zero _ _ hT
  have u0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have ej : (a + b * x ^ 2) ^ j = (c + d * x) ^ j * (a * c⁻¹ + b * x * d⁻¹) ^ j := by
    rw [ev, one_mul, mul_zpow]
  obtain ⟨m4, g4⟩ := L.alg.add _ _ _ hN hU
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := b * (2 * x ^ 1)) (v' := d) (w' := b * d⁻¹) t0 u0 v0 ev (by
      field_simp
      linear_combination -q2)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j u0
    have n4 := zpow_ne_zero j v0
    rw [g1, g2, g3, g4]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (c + d * x) p = y1 at *
    generalize P.pow (a * c⁻¹ + b * x * d⁻¹) p = y2 at *
    generalize (c + d * x) ^ j = y3 at *
    generalize (a * c⁻¹ + b * x * d⁻¹) ^ j = y4 at *
    field_simp

theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[0]! (Function.update integralXEnv "b" (-1)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[1]! (Function.update integralXEnv "b" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_01_02_08Rule074XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
