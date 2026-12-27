module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralNormalizedFactors
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # Removing the cuts of normalized affine factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integral quadratic order removes the affine-factor cuts. -/
def rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.var "p") :: .or (.int (.var "n")) (.gt (.var "c") (.int 0)) :: rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder.heads, rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have J := PowerIdentities.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "p" = p at *
  generalize I.ext.fn "k" [n] = K1 at *
  obtain ⟨hp, hnc, ⟨_, j1, hj1⟩, q1, q2, q3, q4, q5, q6⟩ := hc
  subst hj1
  have sc0 : (a + (b * (x) ^ 2)) = a * (((1 + ((d * x) * (c)⁻¹))) *
      ((1 + ((((-1) * d) * x) * (c)⁻¹)))) := by
    field_simp
    linear_combination x ^ 2 * q1
  have el : c + d * x = c * (1 + d * x * c⁻¹) := by field_simp
  have dn := L.normalized_power_defined J q5 hnc (show P.powDefined (c + d * x) n by grind) el
  have dt : P.powDefined (a + b * x ^ 2) p := by grind
  obtain ⟨dp, dm⟩ := L.factor_powers_defined_of_int hp dt sc0
  obtain ⟨sk0, sg0⟩ := L.take_conjugates J (a := 1) (z := d * x * c⁻¹) (p := p) (.inr J.one)
    (by ring) (by ring) (.inl hp) sc0 dt dp dm
  rw [sg0]
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (n) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (n) (P.pow ((1 + ((d * x) * (c)⁻¹))) (n)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (p) := by grind
  have v01 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (p) (P.pow ((1 + ((d * x) * (c)⁻¹))) (p)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (n + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v00.add L v01).congr (b := (n + p)) (by ring)
  have d3 := v01.1
  have e0 := el
  have u00 : PowerEquals P ((c + (d * x))) (n) (P.pow ((c + (d * x))) (n)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  obtain ⟨d5, w5⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (n + ((-1) * ((j1 : ℤ) : ℂ)))) (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u0n v00n (by
    field_simp)
  have c51 := L.pow.int_defined (c) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((((-1) * ((j1 : ℤ) : ℂ)) + n)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w5 ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    simp only [w1, w2, w5, L.pow.pow_int, zpow_neg_one]
    simp only [z01, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm, inv_pow]
    generalize P.pow v0b (n) = yv0 at *
    generalize P.pow v0b (p) = yv1 at *
    generalize P.pow u0b (n) = yv2 at *
    field_simp

theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut1_instance :
    IntegralCutPointInstance rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[0]! (Function.update integralXEnv "b" (-1)) (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder_cut2_instance :
    IntegralCutPointInstance rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex[1]! (Function.update integralXEnv "b" (-1)) (2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingIntegralAffineOrder, rubi01_01_02_08Rule073XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
