module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralXOrder
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Integral powers of the coordinate in nested powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The powers of `x` needed by the result have integral orders. -/
def rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_01_01Rule029TwoXPowersRewriting with
    id := "integration.rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "n") (.var "p")) :: rubi01_01_01_01Rule029TwoXPowersRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_01_01Rule029TwoXPowersRewriting.heads

theorem rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower.conditions rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower.body rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower.result rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_01_01_01Rule029TwoXPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  have hnp := hc
  have hbase : P.powDefined x m := hF.1
  have hx := L.pow.ne_zero _ _ hbase
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨hbase, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := PowerEquals.of_integral_order L hx hnp
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  have d3 := a2.1
  obtain ⟨d4, w4⟩ := (a0.add L a2).congr (b := (m + (n * p))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (n)) = (a) * P.pow x (n) := by
    try simp only [w4, w5]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * p)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a * P.pow (x) (n))) (p) (P.pow ((a * P.pow (x) (n))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    try simp only [w4, w5, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * p)) = y2 at *
    try generalize P.pow u0b (p) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower.heads rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower.heads, rubi01_01_01_01Rule029TwoXPowersRewriting.heads], fun E _ => ?_⟩
  exact rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower_holds_of_laws (InterpretationLaws.complexWithHeads E)

/-- The powers of `x` needed by the result have integral orders. -/
def rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_01_01Rule040FunctionTimesXPowerRewriting with
    id := "integration.rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "m") (.var "n")) :: rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.heads

theorem rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower.conditions rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower.body rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower.result rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_01_01_01Rule040FunctionTimesXPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨hmn, _, j1, hj1⟩ := hc
  subst hj1
  have hbase : P.powDefined x n := by grind
  have hx := L.pow.ne_zero _ _ hbase
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((m * n)) (P.pow x ((m * n))) := PowerEquals.of_integral_order L hx hmn
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (m + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d3 := a1.1
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (a * P.pow (x) (n)) = (a) * P.pow x (n) := by
    try simp only [w2, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((m * n)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a * P.pow (x) (n))) (m) (P.pow ((a * P.pow (x) (n))) (m)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (m + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c61 := L.pow.int_defined (a) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    try simp only [w2, w4, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w4, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x (n) = y0 at *
    try generalize P.pow x ((m * n)) = y1 at *
    try generalize P.pow u0b (m) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower.heads rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower.heads, rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.heads], fun E _ => ?_⟩
  exact rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower_holds_of_laws (InterpretationLaws.complexWithHeads E)

theorem rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower_instance : IntegralCutPointInstance rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower rubi01_01_01_01Rule029TwoXPowersRewriting.offCutComplex.head! integralXEnv (-2) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_01_01_01Rule029TwoXPowersRewritingIntegralXPower, rubi01_01_01_01Rule029TwoXPowersRewriting] <;> exact ⟨1, by norm_num⟩

theorem rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower_instance : IntegralCutPointInstance rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower rubi01_01_01_01Rule040FunctionTimesXPowerRewriting.offCutComplex.head! integralXEnv (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower, rubi01_01_01_01Rule040FunctionTimesXPowerRewriting]
  · filter_upwards [isOpen_ne.mem_nhds (show (-2 : ℂ) ≠ 0 by norm_num)] with t ht
    integral_cut_point_values [rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower, rubi01_01_01_01Rule040FunctionTimesXPowerRewriting]
    have hone : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    grind
  · integral_cut_point_values [rubi01_01_01_01Rule040FunctionTimesXPowerRewritingIntegralXPower, rubi01_01_01_01Rule040FunctionTimesXPowerRewriting]

end OSR.Rubi
