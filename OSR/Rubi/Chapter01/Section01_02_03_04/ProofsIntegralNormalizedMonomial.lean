module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of monomial-normalized bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def normalizeMonomialSampleWeightedTrinomialProduct (s : String) : ℂ := if s = "a" then -3 else if s = "mn" then -1 else 1

/-- The extracted monomial and normalized base need no cuts at integral `p`. -/
def rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder"
    conditions := [.int (.var "p"),
      .int (.fn "k" (.args [(.var "p")])),
      .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))]
    offCutComplex := [] }

noncomputable def rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder.heads rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder.heads, rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder] at hc hF ⊢
  slope_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "mn"
      = mn, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  have ho := hc.1
  obtain ⟨⟨_, j1, hj1⟩, q1⟩ := hc.2
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by
    obtain ⟨z, hz⟩ := ho
    rw [hz]
    exact ((a1.zpow L z).congr (b := (n * (z : ℂ))) (by ring)).1, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a2.add L ((a1.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : ℂ))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a0.add L (a2.zpow L (-1))).congr (b := (m + (((-1) * n) * p)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  obtain ⟨d8, w8⟩ := (a1.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d9, w9⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  have o0 : ((a + (b * P.pow (x) (((-1) * n)))) + (c * P.pow (x) (n))) =
      ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) := by
    simp only [w3, w4, w5, w6, w7, w8, w9]
    field_simp
  simp only [o0] at hF ⊢
  have e0 : ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) = P.pow x (((-1) * n)) *
      (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) := by
    simp only [w3, w4, w5, w6, w7, w8, w9]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((n * p)) = y2 at *
    field_simp
    ring
  have u00 : PowerEquals P (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n)))) (p)
      (P.pow (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n)))) (p)) := ⟨by grind, rfl⟩
  have dv00 : P.powDefined (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p) := L.proportional_pow_defined_of_int ho u00.1 e0
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)
      (P.pow (((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d10, w10⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have d11 := v00.1
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d12 := u00.1
  obtain ⟨d13, w13⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have l0 : (((b * ((-1) * (P.pow (x) (n)) ^ (-2 : ℤ) * (n * P.pow x (n + -1)))) +
      (c * (n * P.pow x (n + -1))))) * (((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))))⁻¹ =
      (((-1) * n)) * x⁻¹ + (((a * (n * P.pow x (n + -1))) +
      (c * ((2 * n) * P.pow x ((2 * n) + -1))))) * (((b + (a * P.pow (x) (n))) +
      (c * P.pow (x) ((2 * n)))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    simp only [w3, w4, w5, w6, w7, w8, w9]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((n * p)) = y2 at *
    field_simp; ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((((-1) * ((j1 : ℤ) : ℂ)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * (P.pow (x) (n))⁻¹)) + (c * P.pow (x) (n))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w13 ⊢
    generalize ((b + (a * P.pow (x) (n))) + (c * P.pow (x) ((2 * n)))) = v0b at *
    simp only [w3, w4, w5, w6, w7, w8, w9, w10, w13, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w5, w6, w7, w8, w9, one_zpow, zpow_neg_one, inv_zpow, zpow_neg,
      zpow_ofNat, pow_zpow_comm, inv_pow]
    generalize P.pow x (m) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((n * p)) = y2 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    field_simp

theorem rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex[1]! normalizeMonomialSampleWeightedTrinomialProduct 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder, rubi01_02_03_04Rule113XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting]
  all_goals norm_num [normalizeMonomialSampleWeightedTrinomialProduct, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
