module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralXOrder
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of the coordinate in nested powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The powers of `x` needed by the result have integral orders. -/
def rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting with
    id := "integration.rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower"
    conditions := .int (.var "m") :: .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.heads

theorem rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower.conditions rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower.body rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower.result rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨hm, h2p, ⟨_, j1, hj1⟩, q1, q2⟩ := hc
  subst hj1
  have hbase : P.powDefined (e * x) m := by grind
  have hx := right_ne_zero_of_mul (L.pow.ne_zero _ _ hbase)
  have hxpow := PowerEquals.of_integral_order L hx hm
  have sc0 : (e * x) = e * (x) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right) sc0 hbase hxpow.1
  rw [sg0]
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := PowerEquals.of_integral_order L hx h2p
  have a1 : PowerEquals P x (m) (P.pow x (m)) := PowerEquals.of_integral_order L hx hm
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (((PowerEquals.int L x0 j1).zpow L (-2)).add L a0).congr
      (b := (2 * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (a1.add L a0).congr (b := (m + (2 * p))) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (b * (x) ^ 2) = (b) * x ^ 2 := by
    try simp only [w1, w2]
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((b * (x) ^ 2)) (p) (P.pow ((b * (x) ^ 2)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  obtain ⟨d5, w5⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c51 := L.pow.int_defined (b) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w5 ⊢
    try simp only [w1, w2, w5, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, w2, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (p) = yv0 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower.heads rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower.heads, rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  exact rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)

theorem rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower_instance : IntegralCutPointInstance rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.offCutComplex.head! integralXEnv (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewritingIntegralXPower, rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting] <;> exact ⟨1, by norm_num⟩

end OSR.Rubi
