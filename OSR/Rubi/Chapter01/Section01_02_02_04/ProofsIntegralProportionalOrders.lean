module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralRescaledBaseInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral orders of affine and polynomial bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The integral order of the rescaled base removes its branch-cut restriction. -/
def rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "q")) :: rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder.conditions rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder.body rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder.result rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "m" = m, env "p" =
      p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨horder, _, j1, hj1⟩ := hc
  subst hj1
  have e0 : (e * (x) ^ 2) = (e) * x ^ 2 := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * (x) ^ 2)) (q) (P.pow ((e * (x) ^ 2)) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d1 := u00.1
  obtain ⟨d2, w2⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have x0 : x ≠ 0 := by
    rintro rfl
    exact u0n (by simp)
  have e1 : (f * x) = (f) * x := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((f * x)) (m) (P.pow ((f * x)) (m)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have u11 : PowerEquals P ((f * x)) ((2 * q)) (P.pow ((f * x)) ((2 * q))) :=
    ⟨by obtain ⟨k, hk⟩ := horder; rw [hk]; exact L.pow.int_defined _ _ u1n, rfl⟩
  have nu11 := u11.ne_zero L
  have d3 := u10.1
  obtain ⟨d4, w4⟩ := (((PowerEquals.int L u1n j1).zpow L (-2)).add L u11).congr
      (b := (2 * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (u10.add L u11).congr (b := (m + (2 * q))) (by push_cast; ring)
  have k_f : f ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c51 := L.pow.int_defined (e) j1 (by simp_all)
  have c3p : P.pow (f) ((2 * ((j1 : ℤ) : 𝕜))) = ((f) ^ j1) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, ← L.pow.pow_int]; push_cast; ring_nf
  have c3pd := L.pow.int_defined (f) ((2) * j1) (by simp_all)
  push_cast at c3pd
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w2 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (f * x) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z11 := congrArg (· ^ j1) f1
    simp only [mul_zpow] at z11
    simp only [← hu1] at nu10 nu11 u1n w4 w5 ⊢
    try simp only [w2, w4, w5, c3p, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z11, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow u0b (q) = yv0 at *
    try generalize P.pow u1b (m) = yv1 at *
    try generalize P.pow u1b ((2 * q)) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder.heads rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder.heads, rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  exact rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)

/-- The integral order of the rescaled base removes its branch-cut restriction. -/
def rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder : CalculusRule :=
  { rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting with
    id := "integration.rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "q")) :: rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder.heads : List HeadSemantics := rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.heads

theorem rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder.conditions rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder.body rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder.result rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder] at hc hF ⊢
  slope_values [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "f" = f, env "m" = m, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨horder, _, j1, hj1⟩ := hc
  subst hj1
  have e0 : (e * (x) ^ 2) = (e) * x ^ 2 := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((e * (x) ^ 2)) (q) (P.pow ((e * (x) ^ 2)) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d1 := u00.1
  obtain ⟨d2, w2⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have x0 : x ≠ 0 := by
    rintro rfl
    exact u0n (by simp)
  have e1 : (f * x) = (f) * x := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u10 : PowerEquals P ((f * x)) (m) (P.pow ((f * x)) (m)) := ⟨by grind, rfl⟩
  have u1n := L.pow.ne_zero _ _ u10.1
  have nu10 := u10.ne_zero L
  have u11 : PowerEquals P ((f * x)) ((2 * q)) (P.pow ((f * x)) ((2 * q))) :=
    ⟨by obtain ⟨k, hk⟩ := horder; rw [hk]; exact L.pow.int_defined _ _ u1n, rfl⟩
  have nu11 := u11.ne_zero L
  have d3 := u10.1
  obtain ⟨d4, w4⟩ := (((PowerEquals.int L u1n j1).zpow L (-2)).add L u11).congr
      (b := (2 * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (u10.add L u11).congr (b := (m + (2 * q))) (by push_cast; ring)
  have k_f : f ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have c51 := L.pow.int_defined (e) j1 (by simp_all)
  have c3p : P.pow (f) ((2 * ((j1 : ℤ) : 𝕜))) = ((f) ^ j1) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, ← L.pow.pow_int]; push_cast; ring_nf
  have c3pd := L.pow.int_defined (f) ((2) * j1) (by simp_all)
  push_cast at c3pd
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (e * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w2 ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (f * x) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    have z11 := congrArg (· ^ j1) f1
    simp only [mul_zpow] at z11
    simp only [← hu1] at nu10 nu11 u1n w4 w5 ⊢
    try simp only [w2, w4, w5, c3p, L.pow.pow_int, zpow_neg_one]
    simp only [z01, z11, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow u0b (q) = yv0 at *
    try generalize P.pow u1b (m) = yv1 at *
    try generalize P.pow u1b ((2 * q)) = yv2 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder.heads rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder.heads, rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting.heads], fun E _ => ?_⟩
  exact rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)

theorem rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder_instance : IntegralRescaledBaseInstance rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting ["f"] := by
  apply integral_rescaled_base_instance_of_defined (by analytic_power_expression)
  all_goals integral_rescaled_base_values [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingIntegralAffineOrder, rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewriting] <;> exact ⟨1, by norm_num⟩

theorem rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder_instance : IntegralRescaledBaseInstance rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting ["f"] := by
  apply integral_rescaled_base_instance_of_defined (by analytic_power_expression)
  all_goals integral_rescaled_base_values [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingIntegralAffineOrder, rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewriting] <;> exact ⟨1, by norm_num⟩

end OSR.Rubi
