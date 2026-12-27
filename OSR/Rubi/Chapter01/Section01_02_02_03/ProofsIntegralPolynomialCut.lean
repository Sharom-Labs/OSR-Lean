module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # Removing a polynomial cut at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At integral order the transformed power bases need not avoid their old cuts. -/
def rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct : CalculusRule :=
  { rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting with
    id := "integration.rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct"
    conditions := .int (.var "p") :: rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct.heads : List HeadSemantics := rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.heads

theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct.heads rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct.heads, rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct] at hc hF ⊢
  slope_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨ho, ⟨_, j1, hj1⟩, q1⟩ := hc
  subst hj1
  have e0 : ((b * (x) ^ 2) + (c * (x) ^ 4)) = x ^ 2 * ((b + (c * (x) ^ 2))) := by ring
  have hu : P.powDefined (b * x ^ 2 + c * x ^ 4) p := by grind
  have hnon := e0 ▸ L.pow.ne_zero _ _ hu
  have hn := left_ne_zero_of_mul hnon
  have hx : x ≠ 0 := fun h => hn (by simp [h])
  have hv := right_ne_zero_of_mul hnon
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by obtain ⟨n, rfl⟩ := ho; simpa using L.pow.int_defined x (2*n) hx, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  obtain ⟨d1, w1⟩ := (((PowerEquals.int L x0 j1).zpow L (-2)).add L a0).congr
      (b := (2 * (p + ((-1) * ((j1 : ℤ) : ℂ))))) (by push_cast; ring)
  have d2 := a0.1
  have dv00 : P.powDefined ((b + (c * (x) ^ 2))) (p) := by obtain ⟨n, rfl⟩ := ho; exact L.pow.int_defined _ _ hv
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((b + (c * (x) ^ 2))) (p) (P.pow ((b + (c * (x) ^ 2))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d3, w3⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have d4 := v00.1
  have u00 : PowerEquals P (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)
      (P.pow (((b * (x) ^ 2) + (c * (x) ^ 4))) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have l0 : (((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1)))) * (((b * (x) ^ 2) + (c * (x) ^ 4)))⁻¹
      = (2) * x⁻¹ + ((c * (2 * x ^ 1 * 1))) * ((b + (c * (x) ^ 2)))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0
      (by
    try simp only [w1]
    try generalize P.pow x ((2 * p)) = y0 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : ℂ)) + p)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((b * (x) ^ 2) + (c * (x) ^ 4)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    generalize (b + (c * (x) ^ 2)) = v0b at *
    try simp only [w1, w3, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct_cut1_instance :
    IntegralCutPointInstance rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.offCutComplex[0]! (Function.update integralXEnv "b" (-5)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct, rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting]
  all_goals norm_num [Complex.div_re, Complex.div_im, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct_cut2_instance :
    IntegralCutPointInstance rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting.offCutComplex[1]! (Function.update integralXEnv "b" (-5)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingIntegralFactoredProduct, rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewriting]
  all_goals norm_num [Complex.div_re, Complex.div_im, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
