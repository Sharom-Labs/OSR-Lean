module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedLocallyConstantFactor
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
def rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨hp, q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (c + (d * x)) = c * ((1 + ((d * x) * (c)⁻¹))) := by
    field_simp
  have hn : P.powDefined (1 + d * x * c⁻¹) n := L.normalized_power_defined J q6 (by grind) (by grind) sc0
  have ef : a + b * x ^ 2 = c * (1 + d * x * c⁻¹) * (a * c⁻¹ + b * x * d⁻¹) := by
    linear_combination (norm := (field_simp; ring1)) (-x * (c * d)⁻¹) * q1
  obtain ⟨ht, hw⟩ := L.factor_powers_defined_of_int hp (show P.powDefined (a + b * x ^ 2) p by grind)
    (ef.trans (mul_assoc _ _ _))
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := n) q2 sc0 (by grind) hn
  have sc1 : (a + (b * (x) ^ 2)) = a * (((1 + ((d * x) * (c)⁻¹))) *
      (((c + (((-1) * d) * x)) * (c)⁻¹))) := by
    field_simp
    linear_combination x ^ 2 * q1
  obtain ⟨_, hv⟩ := L.factor_powers_defined_of_int hp (show P.powDefined (a + b * x ^ 2) p by grind) sc1
  obtain ⟨sk1, sg1⟩ := L.take_conjugates J (a := 1) (z := ((d * x) * (c)⁻¹)) (p := p) (.inr J.one)
      (by ring1) (by
      field_simp <;> ring) (.inl hp) sc1 (by grind) ht hv
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := c) (p := n) (q := n) 1 0 (-1) ((n + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sd1, se1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := a) (p := p) (q := p) 1 0 (1) ((p + 1))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sp0, se_0⟩ := L.alg.add ((1 + ((d * x) * (c)⁻¹))) (n) (p) (by grind) (by grind)
  rw [sg0, sg1]
  simp only [se0, se1, se_0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (c)⁻¹) + ((b * (d)⁻¹) * x)) = ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) := by
    ring
  simp only [oh0]
  have dv00 : P.powDefined (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)
      (P.pow (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  have d2 := v00.1
  have g_a : a ≠ 0 := by grind
  have g_c : c ≠ 0 := by grind
  have g_d : d ≠ 0 := by grind
  have e0 : ((c + (((-1) * d) * x)) * (c)⁻¹) = (c * (a)⁻¹) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) :=
      by
    linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((a * c * d))⁻¹) * q1
  have u00 : PowerEquals P (((c + (((-1) * d) * x)) * (c)⁻¹)) (p)
      (P.pow (((c + (((-1) * d) * x)) * (c)⁻¹)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : (((((-1) * d) * 1) * (c)⁻¹)) * (((c + (((-1) * d) * x)) * (c)⁻¹))⁻¹ =
      (((b * 1) * (d)⁻¹)) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹)))⁻¹ := logDeriv_eq_of_constant_multiple u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have pb0 : (c + (((-1) * d) * x)) ≠ 0 := fun h => (L.pow.ne_zero _ (p) (by grind) :
      ((c + (((-1) * d) * x)) * (c)⁻¹) ≠ 0) (by rw [h, zero_mul])
  have t0 : ((((-1) * d) * 1)) * ((c + (((-1) * d) * x)))⁻¹ = (((((-1) * d) * 1) * (c)⁻¹)) *
      (((c + (((-1) * d) * x)) * (c)⁻¹))⁻¹ := by
    field_simp
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((p + 1)) * l0 + ((p + 1)) * t0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((c + (((-1) * d) * x)) * (c)⁻¹) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w4 ⊢
    generalize ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) = v0b at *
    simp only [w1, w4, L.pow.pow_int, zpow_neg_one]
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow u0b (p) = yv1 at *
    simp only [f0]
    field_simp

/-- The factors of the polynomial need no complex cuts at integral order. -/
def rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨hp, q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (c + (d * x)) = c * ((1 + ((d * x) * (c)⁻¹))) := by
    field_simp
  have hn : P.powDefined (1 + d * x * c⁻¹) n := L.normalized_power_defined J q6 (by grind) (by grind) sc0
  have ef : a + b * x ^ 2 = c * (1 + d * x * c⁻¹) * (a * c⁻¹ + b * x * d⁻¹) := by
    linear_combination (norm := (field_simp; ring1)) (-x * (c * d)⁻¹) * q1
  obtain ⟨ht, hw⟩ := L.factor_powers_defined_of_int hp (show P.powDefined (a + b * x ^ 2) p by grind)
    (ef.trans (mul_assoc _ _ _))
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := n) q2 sc0 (by grind) hn
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := c) (p := n) (q := n) 1 0 (-1) ((n + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  rw [sg0]
  simp only [se0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (c)⁻¹) + ((b * (d)⁻¹) * x)) = ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) := by
    ring
  simp only [oh0]
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (p) (P.pow ((1 + ((d * x) * (c)⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (n) := by grind
  have v01 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (n) (P.pow ((1 + ((d * x) * (c)⁻¹))) (n)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v01.add L v00).congr (b := (n + p)) (by push_cast; ring)
  have d3 := v01.1
  have dv10 : P.powDefined (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)
      (P.pow (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L v10n (1)).add L v10).congr (b := (p + 1))
      (by push_cast; ring)
  have d5 := v10.1
  have g_c : c ≠ 0 := by grind
  have g_d : d ≠ 0 := by grind
  have e0 : (a + (b * (x) ^ 2)) = (c) * ((1 + ((d * x) * (c)⁻¹))) *
      (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) := by
    linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((c * d))⁻¹) * q1
  have u00 : PowerEquals P ((a + (b * (x) ^ 2))) (p) (P.pow ((a + (b * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((b * (2 * x ^ 1 * 1))) * ((a + (b * (x) ^ 2)))⁻¹ = (((d * 1) * (c)⁻¹)) *
      ((1 + ((d * x) * (c)⁻¹)))⁻¹ + (((b * 1) * (d)⁻¹)) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹)))⁻¹ :=
      logDeriv_of_eq_const_mul_product (k := c) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) ((-1) * ((c * d))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((p + 1)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (b * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w7 ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) = v1b at *
    simp only [w1, w2, w4, w7, L.pow.pow_int, zpow_neg_one]
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow v0b (n) = yv1 at *
    generalize P.pow v1b (p) = yv2 at *
    generalize P.pow u0b (p) = yv3 at *
    simp only [f0]
    field_simp

theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[0]! (Function.update integralXEnv "b" (-1)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[1]! (Function.update integralXEnv "b" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut3_instance :
    IntegralCutPointInstance rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[2]! (Function.update integralXEnv "b" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[0]! (Function.update integralXEnv "b" (-1)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[1]! (Function.update integralXEnv "b" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
