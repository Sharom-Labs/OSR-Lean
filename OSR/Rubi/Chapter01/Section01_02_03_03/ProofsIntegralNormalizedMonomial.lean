module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of monomial-normalized bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def normalizeMonomialSampleShiftedBinomial (s : String) : ℂ := if s = "b" then -2 else if s = "n2" then 2 else 1

/-- The extracted monomial and normalized base need no cuts at integral `p`. -/
def rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder"
    conditions := [.int (.var "p"),
      .int (.fn "k" (.args [(.var "p")])),
      .eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]
    offCutComplex := [] }

noncomputable def rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder.heads rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder.heads, rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder] at hc hF ⊢
  slope_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting] at hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  have ho := hc.1
  obtain ⟨⟨_, j1, hj1⟩, q1⟩ := hc.2
  subst hj1
  obtain rfl : (2 * n) = n2 := q1.symm
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by
    obtain ⟨z, hz⟩ := ho
    rw [hz]
    exact ((a0.zpow L z).congr (b := (n * (z : ℂ))) (by ring)).1, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a0.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d3, w3⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : ℂ))))) (by push_cast; ring)
  have d4 := a1.1
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L (a0.zpow L (2))).congr
      (b := ((2 * n) + (-1))) (by push_cast; ring)
  have e0 : ((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n)))) = P.pow x (n) *
      ((b + (c * P.pow (x) (n)))) := by
    simp only [w2, w3, w5, w6]
    generalize P.pow x (n) = y0 at *
    generalize P.pow x ((n * p)) = y1 at *
    field_simp
  have u00 : PowerEquals P (((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n))))) (p)
      (P.pow (((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n))))) (p)) := ⟨by grind, rfl⟩
  have dv00 : P.powDefined ((b + (c * P.pow (x) (n)))) (p) := L.proportional_pow_defined_of_int ho u00.1 e0
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * P.pow (x) (n)))) (p) (P.pow ((b + (c * P.pow (x) (n)))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d7, w7⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have d8 := v00.1
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d9 := u00.1
  obtain ⟨d10, w10⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have l0 : (((b * (n * P.pow x (n + -1))) + (c * ((2 * n) * P.pow x ((2 * n) + -1))))) *
      (((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n)))))⁻¹ = (n) * x⁻¹ +
      ((c * (n * P.pow x (n + -1)))) * ((b + (c * P.pow (x) (n))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0
      (by
    simp only [w2, w3, w5, w6]
    generalize P.pow x (n) = y0 at *
    generalize P.pow x ((n * p)) = y1 at *
    field_simp; ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((((-1) * ((j1 : ℤ) : ℂ)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * P.pow (x) (n)) + (c * P.pow (x) ((2 * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w10 ⊢
    generalize (b + (c * P.pow (x) (n))) = v0b at *
    simp only [w2, w3, w5, w6, w7, w10, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w3, w5, w6, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    generalize P.pow x (n) = y0 at *
    generalize P.pow x ((n * p)) = y1 at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    field_simp

theorem rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting.offCutComplex[1]! normalizeMonomialSampleShiftedBinomial 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewritingIntegralNormalizedOrder, rubi01_02_03_03Rule010BinomialPowerTimesPowerOfXPowerSumRewriting]
  all_goals norm_num [normalizeMonomialSampleShiftedBinomial, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
