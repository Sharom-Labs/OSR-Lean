module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProductCuts
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of opposite binomial factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def oppositeBinomialProductSampleScaled (s : String) : ℂ :=
  if s = "a1" || s = "a2" then 0 else if s = "b2" then -1 else 1

/-- The combined binomial power is defined at integral order without a cut. -/
def rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct : CalculusRule :=
  { rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct"
    conditions := [.int (.var "p"), .int (.fn "k" (.args [(.var "p")])),
      .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)]
    offCutComplex := [] }

noncomputable def rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct.heads : List HeadSemantics := rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct.heads rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct.heads, rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct] at hc hF ⊢
  slope_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting] at hc hF ⊢
  generalize env "a1" = a1', env "a2" = a2', env "b1" = b1', env "b2" = b2', env "c" = c, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨ho, q1, q2⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have hU : P.powDefined (a1' + b1' * P.pow x n) p := by grind
  have hW : P.powDefined (a2' + b2' * P.pow x n) p := by grind
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : ℂ) = 2 * n by push_cast; ring] at dxx
  obtain ⟨dx1, -⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) dx dx (by push_cast; ring)
  have hy := (L.alg.add x (n + -1) n dx1 dx).2
  rw [show n + -1 + n = 2 * n + -1 by ring] at hy
  have ev : a1' * a2' + b1' * b2' * P.pow x (2 * n) = 1 * (a1' + b1' * P.pow x n) *
      (a2' + b2' * P.pow x n) := by
    rw [hX]
    linear_combination -P.pow x n * q2
  have hV := L.mul_pow_defined_of_int ho hU hW (by simpa only [one_mul] using ev)
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hW hW (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  have ej : (a1' * a2' + b1' * b2' * P.pow x (2 * n)) ^ j = (a1' + b1' * P.pow x n) ^ j *
      (a2' + b2' * P.pow x n) ^ j := by
    rw [ev, one_mul, mul_zpow]
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [hy]
    have s := logDeriv_of_eq_const_mul_product (u' := b1' * b2' * (2 * n * (P.pow x (n + -1) * P.pow x n)))
      (v' := b1' * (n * P.pow x (n + -1))) (w' := b2' * (n * P.pow x (n + -1))) v0 u0 w0 ev (by
      linear_combination -(n * P.pow x (n + -1)) * q2)
    linear_combination -(p + -1 * j) * s
  · rw [g1, g2, g3]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    have n2 := zpow_ne_zero j u0
    have n3 := zpow_ne_zero j w0
    generalize P.pow (a1' * a2' + b1' * b2' * P.pow x (2 * n)) p = y1 at *
    generalize (a1' + b1' * P.pow x n) ^ j = y2 at *
    generalize (a2' + b2' * P.pow x n) ^ j = y3 at *
    field_simp

theorem rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct_instance :
    IntegralCutPointInstance rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting.offCutComplex[0]! oppositeBinomialProductSampleScaled 1 := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct, rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting]
    norm_num [oppositeBinomialProductSampleScaled, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [isOpen_ne.mem_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with t ht
    integral_cut_point_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct, rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting]
    norm_num [oppositeBinomialProductSampleScaled, intValue?_eq_some_iff, ht]
    exact ⟨.inr ⟨1, by norm_num⟩, .inr ⟨1, by norm_num⟩⟩
  · integral_cut_point_values [rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewritingIntegralOppositeProduct, rubi01_01_03_08Rule031XPowerTimesPolynomialTimesTwoBinomialPowersRewriting]
    norm_num [oppositeBinomialProductSampleScaled]

end OSR.Rubi
