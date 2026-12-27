module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral orders in a scaled monomial and normalized power sum -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Neither extracted power needs a slit at these integral orders. -/
def rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders : CalculusRule :=
  { rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting with
    id := "integration.rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders"
    conditions := [.int (.var "m"), .int (.var "p"),
      .int (.fn "k" (.args [(.var "m")])), .int (.fn "k1" (.args [(.var "p")])),
      .eq (.var "jn") (.app2 .add (.var "j") (.var "n"))]
    offCutComplex := [] }

noncomputable def rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders.heads : List HeadSemantics := rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders.heads rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders.heads, rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders] at hc hF ⊢
  slope_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "j" = j, env "jn"
      = jn, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [m] = K1 at *
  generalize I.ext.fn "k1" [p] = K2 at *
  obtain ⟨hm, hp, ⟨_, j1, hj1⟩, ⟨_, j2, hj2⟩, q1⟩ := hc
  subst hj1
  subst hj2
  obtain rfl : (j + n) = jn := q1.symm
  have a0 : PowerEquals P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x m (P.pow x m) := by
    obtain ⟨z, rfl⟩ := hm
    exact ⟨L.pow.int_defined x z (L.pow.ne_zero _ _ a0.1), rfl⟩
  have a3 : PowerEquals P x (j * p) (P.pow x (j * p)) := ⟨by
    obtain ⟨z, rfl⟩ := hp
    exact ((a0.zpow L z).congr (b := j * (z : ℂ)) (by ring)).1, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have na3 := a3.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.add L a1).congr (b := (j + n)) (by ring)
  have d3 := a1.1
  obtain ⟨d4, w4⟩ := (((a2.add L ((PowerEquals.int L x0 j1).zpow L (-1))).add L a3).add L
      ((a0.zpow L j2).zpow L (-1))).congr (b := ((m + ((-1) * ((j1 : ℤ) : ℂ))) +
      (j * (p + ((-1) * ((j2 : ℤ) : ℂ)))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a2.add L a3).congr (b := (m + (j * p))) (by ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (j + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := (((PowerEquals.int L x0 (-1)).add L a0).add L a1).congr (b := ((j + n) + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : e * x = e * x := rfl
  have u00 : PowerEquals P ((e * x)) (m) (P.pow ((e * x)) (m)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have e1 : ((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n)))) = P.pow x (j) *
      ((a + (b * P.pow (x) (n)))) := by
    simp only [w2, w4, w5, w6, w7, w8]
    generalize P.pow x (j) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x (m) = y2 at *
    generalize P.pow x ((j * p)) = y3 at *
    field_simp
  have u10 : PowerEquals P (((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n))))) (p)
      (P.pow (((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n))))) (p)) := ⟨by grind, rfl⟩
  have dv00 : P.powDefined ((a + (b * P.pow (x) (n)))) (p) :=
    L.proportional_pow_defined_of_int hp u10.1 e1
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((a + (b * P.pow (x) (n)))) (p) (P.pow ((a + (b * P.pow (x) (n)))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j2).zpow L (-1))).congr
      (b := (p + ((-1) * ((j2 : ℤ) : ℂ)))) (by push_cast; ring)
  have d10 := v00.1
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have d13 := u10.1
  obtain ⟨d14, w14⟩ := (u10.add L ((PowerEquals.int L u1n j2).zpow L (-1))).congr
      (b := (p + ((-1) * ((j2 : ℤ) : ℂ)))) (by push_cast; ring)
  have l1 : (((a * (j * P.pow x (j + -1))) + (b * ((j + n) * P.pow x ((j + n) + -1))))) *
      (((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n)))))⁻¹ = (j) * x⁻¹ +
      ((b * (n * P.pow x (n + -1)))) * ((a + (b * P.pow (x) (n))))⁻¹ := logarithmic_derivative_xPower_mul u1n v00n x0
      (by
    simp only [w2, w4, w5, w6, w7, w8]
    generalize P.pow x (j) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x (m) = y2 at *
    generalize P.pow x ((j * p)) = y3 at *
    field_simp; ring)
  have c141 := L.pow.int_defined (e) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((((-1) * ((j2 : ℤ) : ℂ)) + p)) * l1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * x) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = ((a * P.pow (x) (j)) + (b * P.pow (x) ((j + n)))) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z12 := congrArg (· ^ j2) f1
    simp only [mul_zpow] at z12
    simp only [← hu1] at nu10 u1n w14 ⊢
    generalize (a + (b * P.pow (x) (n))) = v0b at *
    simp only [w2, w4, w5, w6, w7, w8, w9, w12, w14, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z12, w2, w4, w5, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg,
      zpow_ofNat, pow_zpow_comm, inv_pow]
    generalize P.pow x (j) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x (m) = y2 at *
    generalize P.pow x ((j * p)) = y3 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (m) = yv1 at *
    generalize P.pow u1b (p) = yv2 at *
    field_simp

def normalizedScaledSumProductSample (s : String) : ℂ := if s = "a" then -2 else if s = "jn" then 2 else 1

theorem rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders_instance :
    IntegralCutPointInstance rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting.offCutComplex[1]! normalizedScaledSumProductSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewritingIntegralNormalizedOrders, rubi01_01_04_03Rule009XPowerTimesPowerOfXPowerSumTimesBinomialPowerRewriting]
  all_goals norm_num [normalizedScaledSumProductSample, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
