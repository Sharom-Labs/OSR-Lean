module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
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
def rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨hp, q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (d + (e * x)) = d * ((1 + ((e * x) * (d)⁻¹))) := by
    field_simp
  have hn : P.powDefined (1 + e * x * d⁻¹) m := L.normalized_power_defined J q6 (by grind) (by grind) sc0
  have ef : a + c * x ^ 2 = d * (1 + e * x * d⁻¹) * (a * d⁻¹ + c * x * e⁻¹) := by
    linear_combination (norm := (field_simp; ring1)) (-x * (d * e)⁻¹) * q1
  obtain ⟨ht, hw⟩ := L.factor_powers_defined_of_int hp (show P.powDefined (a + c * x ^ 2) p by grind)
    (ef.trans (mul_assoc _ _ _))
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) q2 sc0 (by grind) hn
  have sc1 : (a + (c * (x) ^ 2)) = a * (((1 + ((e * x) * (d)⁻¹))) *
      (((d + (((-1) * e) * x)) * (d)⁻¹))) := by
    field_simp
    linear_combination x ^ 2 * q1
  obtain ⟨_, hv⟩ := L.factor_powers_defined_of_int hp (show P.powDefined (a + c * x ^ 2) p by grind) sc1
  obtain ⟨sk1, sg1⟩ := L.take_conjugates J (a := 1) (z := ((e * x) * (d)⁻¹)) (p := p) (.inr J.one)
      (by ring1) (by
      field_simp <;> ring) (.inl hp) sc1 (by grind) ht hv
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := d) (p := m) (q := m) 1 0 (-1) ((m + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sd1, se1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := a) (p := p) (q := p) 1 0 (1) ((p + 1))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sp0, se_0⟩ := L.alg.add ((1 + ((e * x) * (d)⁻¹))) (m) (p) (by grind) (by grind)
  rw [sg0, sg1]
  simp only [se0, se1, se_0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by
    ring
  simp only [oh0]
  have dv00 : P.powDefined (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)
      (P.pow (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  have d2 := v00.1
  have g_a : a ≠ 0 := by grind
  have g_d : d ≠ 0 := by grind
  have g_e : e ≠ 0 := by grind
  have e0 : ((d + (((-1) * e) * x)) * (d)⁻¹) = (d * (a)⁻¹) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) :=
      by
    linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((a * d * e))⁻¹) * q1
  have u00 : PowerEquals P (((d + (((-1) * e) * x)) * (d)⁻¹)) (p)
      (P.pow (((d + (((-1) * e) * x)) * (d)⁻¹)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : (((((-1) * e) * 1) * (d)⁻¹)) * (((d + (((-1) * e) * x)) * (d)⁻¹))⁻¹ =
      (((c * 1) * (e)⁻¹)) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))⁻¹ := logDeriv_eq_of_constant_multiple u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have pb0 : (d + (((-1) * e) * x)) ≠ 0 := fun h => (L.pow.ne_zero _ (p) (by grind) :
      ((d + (((-1) * e) * x)) * (d)⁻¹) ≠ 0) (by rw [h, zero_mul])
  have t0 : ((((-1) * e) * 1)) * ((d + (((-1) * e) * x)))⁻¹ = (((((-1) * e) * 1) * (d)⁻¹)) *
      (((d + (((-1) * e) * x)) * (d)⁻¹))⁻¹ := by
    field_simp
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((p + 1)) * l0 + ((p + 1)) * t0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((d + (((-1) * e) * x)) * (d)⁻¹) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w4 ⊢
    generalize ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) = v0b at *
    simp only [w1, w4, L.pow.pow_int, zpow_neg_one]
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    simp only [f0]
    field_simp

/-- The factors of the polynomial need no complex cuts at integral order. -/
def rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨hp, q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (d + (e * x)) = d * ((1 + ((e * x) * (d)⁻¹))) := by
    field_simp
  have hn : P.powDefined (1 + e * x * d⁻¹) m := L.normalized_power_defined J q6 (by grind) (by grind) sc0
  have ef : a + c * x ^ 2 = d * (1 + e * x * d⁻¹) * (a * d⁻¹ + c * x * e⁻¹) := by
    linear_combination (norm := (field_simp; ring1)) (-x * (d * e)⁻¹) * q1
  obtain ⟨ht, hw⟩ := L.factor_powers_defined_of_int hp (show P.powDefined (a + c * x ^ 2) p by grind)
    (ef.trans (mul_assoc _ _ _))
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) q2 sc0 (by grind) hn
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := d) (p := m) (q := m) 1 0 (-1) ((m + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  rw [sg0]
  simp only [se0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by
    ring
  simp only [oh0]
  have dv00 : P.powDefined ((1 + ((e * x) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((e * x) * (d)⁻¹))) (p) (P.pow ((1 + ((e * x) * (d)⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((e * x) * (d)⁻¹))) (m) := by grind
  have v01 : PowerEquals P ((1 + ((e * x) * (d)⁻¹))) (m) (P.pow ((1 + ((e * x) * (d)⁻¹))) (m)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v01.add L v00).congr (b := (m + p)) (by push_cast; ring)
  have d3 := v01.1
  have dv10 : P.powDefined (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)
      (P.pow (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L v10n (1)).add L v10).congr (b := (p + 1))
      (by push_cast; ring)
  have d5 := v10.1
  have g_d : d ≠ 0 := by grind
  have g_e : e ≠ 0 := by grind
  have e0 : (a + (c * (x) ^ 2)) = (d) * ((1 + ((e * x) * (d)⁻¹))) *
      (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) := by
    linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((d * e))⁻¹) * q1
  have u00 : PowerEquals P ((a + (c * (x) ^ 2))) (p) (P.pow ((a + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((c * (2 * x ^ 1 * 1))) * ((a + (c * (x) ^ 2)))⁻¹ = (((e * 1) * (d)⁻¹)) *
      ((1 + ((e * x) * (d)⁻¹)))⁻¹ + (((c * 1) * (e)⁻¹)) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))⁻¹ :=
      logDeriv_of_eq_const_mul_product (k := d) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) ((-1) * ((d * e))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((p + 1)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w7 ⊢
    generalize (1 + ((e * x) * (d)⁻¹)) = v0b at *
    generalize ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) = v1b at *
    simp only [w1, w2, w4, w7, L.pow.pow_int, zpow_neg_one]
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow v0b (m) = yv1 at *
    generalize P.pow v1b (p) = yv2 at *
    generalize P.pow u0b (p) = yv3 at *
    simp only [f0]
    field_simp

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[0]! (Function.update integralXEnv "c" (-1)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[1]! (Function.update integralXEnv "c" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut3_instance :
    IntegralCutPointInstance rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[2]! (Function.update integralXEnv "c" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[0]! (Function.update integralXEnv "c" (-1)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[1]! (Function.update integralXEnv "c" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
