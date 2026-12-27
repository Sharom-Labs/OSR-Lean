module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # Removing a polynomial cut at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral order the transformed power bases need not avoid their old cuts. -/
def rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder : CalculusRule :=
  { rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting with
    id := "integration.rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder"
    conditions := .int (.var "p") :: rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder.heads : List HeadSemantics := rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.heads

theorem rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder.heads rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder.heads, rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder] at hc hF ⊢
  slope_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨ho, ⟨k0, j, hj⟩, q2, q3, q4, q5, q6, q7⟩ := hc
  subst hj
  obtain ⟨hR, hS⟩ := hF
  have ew : -1 * c + -1 * d * x ^ 2 = -(c + d * x ^ 2) := by ring
  have e1 : -1 * a * c + -1 * b * d * x ^ 4 =
      (a + b * x ^ 2) * (-1 * c + -1 * d * x ^ 2) := by
    linear_combination x ^ 2 * q2
  have hW : P.powDefined (-1 * c + -1 * d * x ^ 2) p := by
    obtain ⟨n, rfl⟩ := ho
    exact L.pow.int_defined _ _ (ew ▸ neg_ne_zero.mpr (L.pow.ne_zero _ _ hS))
  have hT : P.powDefined (-1 * a * c + -1 * b * d * x ^ 4) p := by
    obtain ⟨n, rfl⟩ := ho
    exact L.pow.int_defined _ _ (e1 ▸ mul_ne_zero (L.pow.ne_zero _ _ hR) (L.pow.ne_zero _ _ hW))
  have hT2 : P.pow (-1 * a * c + -1 * b * d * x ^ 4) p =
      P.pow (a + b * x ^ 2) p * P.pow (-1 * c + -1 * d * x ^ 2) p := by
    obtain ⟨n, rfl⟩ := ho
    rw [e1, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]
  have s0 := L.pow.ne_zero _ _ hS
  have w0 := L.pow.ne_zero _ _ hW
  obtain ⟨m3, m4⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hS hS (by push_cast; ring)
  obtain ⟨m5, m6⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hW hW (by push_cast; ring)
  have m7 := L.pow.int_defined (-1) j (by norm_num)
  refine ⟨hT, by grind, ?_, ?_⟩
  · rw [ew]
    field_simp
    ring
  · have n1 := L.pow_ne hW
    have n2 : (-1 : ℂ) ^ j ≠ 0 := zpow_ne_zero _ (by norm_num)
    have n3 := zpow_ne_zero j s0
    rw [hT2, m4, m6, L.pow.pow_int]
    have e4 : (-1 * c + -1 * d * x ^ 2) ^ (-j) = ((-1) ^ j * (c + d * x ^ 2) ^ j)⁻¹ := by
      rw [ew, neg_eq_neg_one_mul, mul_zpow, zpow_neg, zpow_neg, mul_inv]
    simp only [e4, zpow_neg, zpow_zero, zpow_one, mul_one]
    clear e4 hT2 m6
    generalize P.pow (-1 * c + -1 * d * x ^ 2) p = w at *
    field_simp

theorem rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder_cut1_instance :
    IntegralCutPointInstance rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.offCutComplex[0]! (Function.update integralXEnv "d" (-1)) (1 / 2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder, rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting]
  all_goals norm_num [Complex.div_re, Complex.div_im, intValue?_eq_some_iff]

theorem rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder_cut2_instance :
    IntegralCutPointInstance rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting.offCutComplex[1]! (Function.update integralXEnv "d" (-1)) (1 / 2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewritingIntegralPolynomialOrder, rubi01_01_02_03Rule009TwoQuadraticBinomialPowersRewriting]
  all_goals norm_num [Complex.div_re, Complex.div_im, intValue?_eq_some_iff]

end OSR.Rubi
