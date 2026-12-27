module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of monomial-normalized bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def normalizeMonomialSampleBinomial (s : String) : ℂ := if s = "a" then -2 else if s = "n" then 2 else 1

/-- The extracted monomial and normalized base need no cuts at integral `p`. -/
def rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi01_01_04_01Rule014PowerOfXPowerSumRewriting with
    id := "integration.rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder"
    conditions := [.int (.var "p"),
      .int (.fn "k" (.args [(.var "p")]))]
    offCutComplex := [] }

noncomputable def rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi01_01_04_01Rule014PowerOfXPowerSumRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder.heads rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder.heads, rubi01_01_04_01Rule014PowerOfXPowerSumRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder] at hc hF ⊢
  slope_values [rubi01_01_04_01Rule014PowerOfXPowerSumRewriting] at hF ⊢
  generalize env "a" = a, env "b" = b, env "j" = j, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  have ho := hc.1
  obtain ⟨_, j1, hj1⟩ := hc.2
  subst hj1
  have a0 : PowerEquals P x (j) (P.pow x (j)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((j * p)) (P.pow x ((j * p))) := ⟨by
    obtain ⟨z, hz⟩ := ho
    rw [hz]
    exact ((a0.zpow L z).congr (b := (j * (z : ℂ))) (by ring)).1, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a2.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (j * (p + ((-1) * ((j1 : ℤ) : ℂ))))) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a1.add L (a0.zpow L (-1))).congr (b := (n + ((-1) * j))) (by push_cast; ring)
  have d5 := a2.1
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (j + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d8, w8⟩ := (((PowerEquals.int L x0 (-1)).add L a1).add L (a0.zpow L (-1))).congr
      (b := ((n + ((-1) * j)) + (-1))) (by push_cast; ring)
  have e0 : ((a * P.pow (x) (j)) + (b * P.pow (x) (n))) = P.pow x (j) *
      ((a + (b * P.pow (x) ((n + ((-1) * j)))))) := by
    simp only [w3, w4, w6, w7, w8]
    generalize P.pow x (j) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((j * p)) = y2 at *
    field_simp
  have u00 : PowerEquals P (((a * P.pow (x) (j)) + (b * P.pow (x) (n)))) (p)
      (P.pow (((a * P.pow (x) (j)) + (b * P.pow (x) (n)))) (p)) := ⟨by grind, rfl⟩
  have dv00 : P.powDefined ((a + (b * P.pow (x) ((n + ((-1) * j)))))) (p) := L.proportional_pow_defined_of_int ho u00.1 e0
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((a + (b * P.pow (x) ((n + ((-1) * j)))))) (p)
      (P.pow ((a + (b * P.pow (x) ((n + ((-1) * j)))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have d10 := v00.1
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have l0 : (((a * (j * P.pow x (j + -1))) + (b * (n * P.pow x (n + -1))))) *
      (((a * P.pow (x) (j)) + (b * P.pow (x) (n))))⁻¹ = (j) * x⁻¹ +
      ((b * ((n + ((-1) * j)) * P.pow x ((n + ((-1) * j)) + -1)))) *
      ((a + (b * P.pow (x) ((n + ((-1) * j))))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    simp only [w3, w4, w6, w7, w8]
    generalize P.pow x (j) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((j * p)) = y2 at *
    field_simp; ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((((-1) * ((j1 : ℤ) : ℂ)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a * P.pow (x) (j)) + (b * P.pow (x) (n))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    generalize (a + (b * P.pow (x) ((n + ((-1) * j))))) = v0b at *
    simp only [w3, w4, w6, w7, w8, w9, w12, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    generalize P.pow x (j) = y0 at *
    generalize P.pow x (n) = y1 at *
    generalize P.pow x ((j * p)) = y2 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    field_simp

theorem rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder rubi01_01_04_01Rule014PowerOfXPowerSumRewriting.offCutComplex[1]! normalizeMonomialSampleBinomial 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_04_01Rule014PowerOfXPowerSumRewritingIntegralNormalizedOrder, rubi01_01_04_01Rule014PowerOfXPowerSumRewriting]
  all_goals norm_num [normalizeMonomialSampleBinomial, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
