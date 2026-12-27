module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegralFactoredProducts
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-! # Integral powers of the factors of a quartic trinomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integral quartic powers require neither of the factored bases to avoid the cut. -/
def rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder : CalculusRule :=
  { rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder"
    conditions := .int (.var "p") :: rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder.heads : List HeadSemantics := rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder.heads rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder.heads, rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder] at hc hF ⊢
  slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting] at hc hF ⊢
  have qd := L.termIsDefined_of_defined hc.2.2.1
  slope_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting] at qd
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨hp, q1, q2, q3, q4⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have s2 := L.root_sq _ qd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by grind
  have pr : (b + s) * (b + -1 * s) = 4 * a * c := by linear_combination -s2
  have a0 : a ≠ 0 := by grind
  have h0 : c ≠ 0 := by grind
  have pn : (b + s) * (b + -1 * s) ≠ 0 := pr ▸ mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
  have b1 := left_ne_zero_of_mul pn
  have b2 := right_ne_zero_of_mul pn
  have h1 := mul_inv_cancel₀ b1
  have h2 := mul_inv_cancel₀ b2
  have p1 : 4 * a * c * ((b + s)⁻¹ * (b + -1 * s)⁻¹) = 1 := by
    linear_combination (b + s) * (b + s)⁻¹ * h2 + h1 - (b + s)⁻¹ * (b + -1 * s)⁻¹ * pr
  have p2 : 2 * a * c * ((b + s)⁻¹ + (b + -1 * s)⁻¹) = b := by
    linear_combination -2 * a * c * (b + s)⁻¹ * h2 - 2 * a * c * (b + -1 * s)⁻¹ * h1 + b * p1
  have ev : a + b * x ^ 2 + c * x ^ 4 = a * (1 + 2 * c * x ^ 2 * (b + s)⁻¹) *
      (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) := by
    linear_combination -x ^ 2 * p2 - c * x ^ 2 ^ 2 * p1
  obtain ⟨hU, hV⟩ := L.factor_powers_defined_of_int hp hT (ev.trans (mul_assoc _ _ _))
  have t0 := L.pow.ne_zero _ _ hT
  have u0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have m4 := L.pow.int_defined a j (by grind)
  have ej : (a + b * x ^ 2 + c * x ^ 4) ^ j = a ^ j * (1 + 2 * c * x ^ 2 * (b + s)⁻¹) ^ j *
      (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) ^ j := by
    rw [ev, mul_zpow, mul_zpow]
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := b * (2 * x ^ 1) + c * (4 * x ^ 3))
      (v' := 2 * c * (2 * x ^ 1) * (b + s)⁻¹)
      (w' := 2 * c * (2 * x ^ 1) * (b + -1 * s)⁻¹) t0 u0 v0 ev (by
        linear_combination -(2 * x ^ 1) * p2 - 2 * c * x ^ 2 * (2 * x ^ 1) * p1)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j u0
    have n4 := zpow_ne_zero j v0
    have n5 := zpow_ne_zero j a0
    rw [g1, g2, g3, L.pow.pow_int]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (1 + 2 * c * x ^ 2 * (b + s)⁻¹) p = y1 at *
    generalize P.pow (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) p = y2 at *
    generalize (1 + 2 * c * x ^ 2 * (b + s)⁻¹) ^ j = y3 at *
    generalize (1 + 2 * c * x ^ 2 * (b + -1 * s)⁻¹) ^ j = y4 at *
    generalize a ^ j = y5 at *
    field_simp

/-- Integral quartic powers require neither of the factored bases to avoid the cut. -/
def rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder : CalculusRule :=
  { rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder"
    conditions := .int (.var "p") :: rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder.heads : List HeadSemantics := rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder.heads rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder .complex :=
  rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_holds_off_all_cuts

def quarticFactorEnv (s : String) : ℂ := if s = "b" then -5 else if s = "c" then 4 else 1

private theorem quartic_factor_root_order : intValue? (2 : ℂ) = some 2 :=
  (intValue?_eq_some_iff _ _).2 (by norm_num)

private theorem quartic_factor_sqrt_nine : ComplexFunctions.sqrt (9 : ℂ) = 3 := by
  rw [complex_sqrt_nine, show Real.sqrt 9 = 3 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  norm_num

theorem rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_plus_instance :
    IntegralCutPointInstance rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.offCutComplex[0]! quarticFactorEnv 2 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder, rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting]
  all_goals norm_num [quarticFactorEnv, quartic_factor_root_order, quartic_factor_sqrt_nine, Complex.mem_slitPlane_iff]
  exact ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩

theorem rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_minus_instance :
    IntegralCutPointInstance rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting.offCutComplex[1]! quarticFactorEnv 2 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder, rubi01_02_02_02Rule043XPowerTimesQuarticTrinomialPowerRewriting]
  all_goals norm_num [quarticFactorEnv, quartic_factor_root_order, quartic_factor_sqrt_nine, Complex.mem_slitPlane_iff]
  exact ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩

theorem rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_plus_instance :
    IntegralCutPointInstance rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.offCutComplex[0]! quarticFactorEnv 2 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder, rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting]
  all_goals norm_num [quarticFactorEnv, quartic_factor_root_order, quartic_factor_sqrt_nine, Complex.mem_slitPlane_iff]
  exact ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩

theorem rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder_minus_instance :
    IntegralCutPointInstance rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting.offCutComplex[1]! quarticFactorEnv 2 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewritingIntegralPolynomialOrder, rubi01_02_02_02Version4_16Rule020XPowerTimesQuarticTrinomialPowerRewriting]
  all_goals norm_num [quarticFactorEnv, quartic_factor_root_order, quartic_factor_sqrt_nine, Complex.mem_slitPlane_iff]
  exact ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩

end OSR.Rubi
