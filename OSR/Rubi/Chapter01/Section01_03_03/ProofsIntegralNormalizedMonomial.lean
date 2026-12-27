module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of monomial-normalized bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def normalizeMonomialSamplePowerSum (s : String) : ℂ := if s = "a" then -2 else if s = "s" then 2 else 1

/-- The extracted monomial and normalized base need no cuts at integral `p`. -/
def rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi01_03_03Rule021PowerOfXPowerSumRewriting with
    id := "integration.rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder"
    conditions := [.int (.var "p")]
    offCutComplex := [] }

noncomputable def rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi01_03_03Rule021PowerOfXPowerSumRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder.heads rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder.heads, rubi01_03_03Rule021PowerOfXPowerSumRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder] at hc hF ⊢
  slope_values [rubi01_03_03Rule021PowerOfXPowerSumRewriting] at hF ⊢
  generalize env "Fx" = Fx, env "a" = a, env "b" = b, env "p" = p, env "r" = r, env "s" = s at *
  have ho := hc
  have a0 : PowerEquals P x (r) (P.pow x (r)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (s) (P.pow x (s)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((p * r)) (P.pow x ((p * r))) := ⟨by
    obtain ⟨z, hz⟩ := ho
    rw [hz]
    exact ((a0.zpow L z).congr (b := ((z : ℂ) * r)) (by ring)).1, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := (a1.add L (a0.zpow L (-1))).congr (b := (s + ((-1) * r))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (r + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (s + (-1)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := (((PowerEquals.int L x0 (-1)).add L a1).add L (a0.zpow L (-1))).congr
      (b := ((s + ((-1) * r)) + (-1))) (by push_cast; ring)
  have e0 : ((a * P.pow (x) (r)) + (b * P.pow (x) (s))) = P.pow x (r) *
      ((a + (b * P.pow (x) ((s + ((-1) * r)))))) := by
    simp only [w4, w5, w6, w7]
    generalize P.pow x (r) = y0 at *
    generalize P.pow x (s) = y1 at *
    generalize P.pow x ((p * r)) = y2 at *
    field_simp
  have u00 : PowerEquals P (((a * P.pow (x) (r)) + (b * P.pow (x) (s)))) (p)
      (P.pow (((a * P.pow (x) (r)) + (b * P.pow (x) (s)))) (p)) := ⟨by grind, rfl⟩
  have dv00 : P.powDefined ((a + (b * P.pow (x) ((s + ((-1) * r)))))) (p) := L.proportional_pow_defined_of_int ho u00.1 e0
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((a + (b * P.pow (x) ((s + ((-1) * r)))))) (p)
      (P.pow ((a + (b * P.pow (x) ((s + ((-1) * r)))))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d8 := v00.1
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  have l0 : (((a * (r * P.pow x (r + -1))) + (b * (s * P.pow x (s + -1))))) *
      (((a * P.pow (x) (r)) + (b * P.pow (x) (s))))⁻¹ = (r) * x⁻¹ +
      ((b * ((s + ((-1) * r)) * P.pow x ((s + ((-1) * r)) + -1)))) *
      ((a + (b * P.pow (x) ((s + ((-1) * r))))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    simp only [w4, w5, w6, w7]
    generalize P.pow x (r) = y0 at *
    generalize P.pow x (s) = y1 at *
    generalize P.pow x ((p * r)) = y2 at *
    field_simp; ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a * P.pow (x) (r)) + (b * P.pow (x) (s))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize (a + (b * P.pow (x) ((s + ((-1) * r))))) = v0b at *
    generalize P.pow x (r) = y0 at *
    generalize P.pow x (s) = y1 at *
    generalize P.pow x ((p * r)) = y2 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    field_simp

theorem rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder rubi01_03_03Rule021PowerOfXPowerSumRewriting.offCutComplex[1]! normalizeMonomialSamplePowerSum 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_03_03Rule021PowerOfXPowerSumRewritingIntegralNormalizedOrder, rubi01_03_03Rule021PowerOfXPowerSumRewriting]
  all_goals norm_num [normalizeMonomialSamplePowerSum, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
