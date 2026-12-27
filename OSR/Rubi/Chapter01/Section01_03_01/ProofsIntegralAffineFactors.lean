module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralNormalizedFactors
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # Removing cuts of affine factors at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The factors of the polynomial need no complex cuts at integral order. -/
def rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_03_01Rule003CubicPowerRewriting with
    id := "integration.rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_03_01Rule003CubicPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_03_01Rule003CubicPowerRewriting.heads

theorem rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder.heads rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder.heads, rubi01_03_01Rule003CubicPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_03_01Rule003CubicPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨hp, q1, q2⟩ := hc
  have g_a : a ≠ 0 := by grind
  have e0 : ((a + (b * x)) + (d * (x) ^ 3)) = (1 * ((27 * a ^ 2))⁻¹) *
      (((3 * a) + (((-1) * b) * x))) * (((3 * a) + ((2 * b) * x))) ^ 2 := by
    linear_combination (norm := (field_simp; ring1)) (x ^ 3 * ((27 * a ^ 2))⁻¹) * q1
  have u00 : PowerEquals P (((a + (b * x)) + (d * (x) ^ 3))) (p)
      (P.pow (((a + (b * x)) + (d * (x) ^ 3))) (p)) := ⟨by grind, rfl⟩
  obtain ⟨dv00, dv10⟩ := L.cubic_factor_powers_defined hp u00.1 e0
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((3 * a) + (((-1) * b) * x))) (p)
      (P.pow (((3 * a) + (((-1) * b) * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P (((3 * a) + ((2 * b) * x))) ((2 * p))
      (P.pow (((3 * a) + ((2 * b) * x))) ((2 * p))) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  have d2 := v10.1
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : (((b * 1) + (d * (3 * x ^ 2 * 1)))) * (((a + (b * x)) + (d * (x) ^ 3)))⁻¹ = (1) *
      (((((-1) * b) * 1)) * (((3 * a) + (((-1) * b) * x)))⁻¹) + (2) *
      ((((2 * b) * 1)) * (((3 * a) + ((2 * b) * x)))⁻¹) := logDeriv_of_two_powers u0n v00n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * x)) + (d * (x) ^ 3)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((3 * a) + (((-1) * b) * x)) = v0b at *
    generalize ((3 * a) + ((2 * b) * x)) = v1b at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow v1b ((2 * p)) = yv1 at *
    generalize P.pow u0b (p) = yv2 at *
    field_simp

/-- The factors of the polynomial need no complex cuts at integral order. -/
def rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting with
    id := "integration.rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.heads

theorem rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder.heads rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder.heads, rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p at *
  obtain ⟨hp, q1, q2⟩ := hc
  have g_a : a ≠ 0 := by grind
  have e0 : ((a + (b * x)) + (d * (x) ^ 3)) = (1 * ((27 * a ^ 2))⁻¹) *
      (((3 * a) + (((-1) * b) * x))) * (((3 * a) + ((2 * b) * x))) ^ 2 := by
    linear_combination (norm := (field_simp; ring1)) (x ^ 3 * ((27 * a ^ 2))⁻¹) * q1
  have u00 : PowerEquals P (((a + (b * x)) + (d * (x) ^ 3))) (p)
      (P.pow (((a + (b * x)) + (d * (x) ^ 3))) (p)) := ⟨by grind, rfl⟩
  obtain ⟨dv00, dv10⟩ := L.cubic_factor_powers_defined hp u00.1 e0
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((3 * a) + (((-1) * b) * x))) (p)
      (P.pow (((3 * a) + (((-1) * b) * x))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have d1 := v00.1
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P (((3 * a) + ((2 * b) * x))) ((2 * p))
      (P.pow (((3 * a) + ((2 * b) * x))) ((2 * p))) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  have d2 := v10.1
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  have l0 : (((b * 1) + (d * (3 * x ^ 2 * 1)))) * (((a + (b * x)) + (d * (x) ^ 3)))⁻¹ = (1) *
      (((((-1) * b) * 1)) * (((3 * a) + (((-1) * b) * x)))⁻¹) + (2) *
      ((((2 * b) * 1)) * (((3 * a) + ((2 * b) * x)))⁻¹) := logDeriv_of_two_powers u0n v00n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((a + (b * x)) + (d * (x) ^ 3)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    generalize ((3 * a) + (((-1) * b) * x)) = v0b at *
    generalize ((3 * a) + ((2 * b) * x)) = v1b at *
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow v1b ((2 * p)) = yv1 at *
    generalize P.pow u0b (p) = yv2 at *
    field_simp

def integralCubicFactorEnv (s : String) : ℂ := if s = "a" then 2 else if s = "b" then 3 else if s = "d" then -1 else 1

theorem rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder rubi01_03_01Rule003CubicPowerRewriting.offCutComplex[0]! integralCubicFactorEnv (3) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder, rubi01_03_01Rule003CubicPowerRewriting]
  all_goals norm_num [integralCubicFactorEnv, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

theorem rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder rubi01_03_01Rule003CubicPowerRewriting.offCutComplex[1]! integralCubicFactorEnv (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_03_01Rule003CubicPowerRewritingIntegralAffineOrder, rubi01_03_01Rule003CubicPowerRewriting]
  all_goals norm_num [integralCubicFactorEnv, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

theorem rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.offCutComplex[0]! integralCubicFactorEnv (3) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder, rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting]
  all_goals norm_num [integralCubicFactorEnv, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

theorem rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting.offCutComplex[1]! integralCubicFactorEnv (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_03_01Rule013LinearPowerTimesCubicPowerRewritingIntegralAffineOrder, rubi01_03_01Rule013LinearPowerTimesCubicPowerRewriting]
  all_goals norm_num [integralCubicFactorEnv, intValue?_eq_some_iff]
  all_goals exact ⟨1, by norm_num⟩

end OSR.Rubi
