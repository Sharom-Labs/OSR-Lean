module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCoordinateInstances
public import OSR.Toolkit.IntegralCutPointInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralCoordinateCut
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-! # Factoring coordinate powers across the cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the cut of the other base; the needed coordinate power has integral order. -/
def rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_03_01Version4_16Rule001XPowerRewriting with
    id := "integration.rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.var "n") (.var "p")) :: rubi01_01_03_01Version4_16Rule001XPowerRewriting.conditions
    offCutComplex := rubi01_01_03_01Version4_16Rule001XPowerRewriting.offCutComplex.tail }

noncomputable def rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_03_01Version4_16Rule001XPowerRewriting.heads

private theorem rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower.conditions rubi01_01_03_01Version4_16Rule001XPowerRewriting.body F'
      [((.var "x"), (.var "n")), ((.var "x"), (.app2 .mul (.var "n") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower.conditions F' rubi01_01_03_01Version4_16Rule001XPowerRewriting.result rubi01_01_03_01Version4_16Rule001XPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  have hc : AllConditionsHold I P env rubi01_01_03_01Version4_16Rule001XPowerRewriting.conditions := hc.2
  slope_values [rubi01_01_03_01Version4_16Rule001XPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨_, j1, hj1⟩ := hc
  subst hj1
  have a0 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x ((n * p)) (P.pow x ((n * p))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.add L ((a0.zpow L j1).zpow L (-1))).congr
      (b := (n * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  have d3 := a1.1
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L x0 (-1)).add L a0).congr (b := (n + (-1)))
      (by push_cast; ring)
  have e0 : (b * P.pow (x) (n)) = (b) * P.pow x (n) := by
    simp only [w2, w4]
    all_goals try generalize P.pow x (n) = y0 at *
    all_goals try generalize P.pow x ((n * p)) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((b * P.pow (x) (n))) (p) (P.pow ((b * P.pow (x) (n))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d5 := u00.1
  obtain ⟨d6, w6⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c61 := L.pow.int_defined (b) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * P.pow (x) (n)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w6 ⊢
    simp only [w2, w4, w6, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w4, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    generalize P.pow x (n) = y0 at *
    generalize P.pow x ((n * p)) = y1 at *
    generalize P.pow u0b (p) = yv0 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower.heads rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower.heads, rubi01_01_03_01Version4_16Rule001XPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower_holds_of_laws L (restrictedIntegrandHasValueAndPowers_integral_coordinate (es := []) (ps := []) ?_)
  intro env I₀ P₀ hc x hF z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  all_goals
    refine .inr (.inr ⟨rfl, ?_⟩)
    slope_values [rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower] at hc hF ⊢
    slope_values [rubi01_01_03_01Version4_16Rule001XPowerRewriting] at hc hF ⊢
    have hbase : P.powDefined x (env "n") := by grind
    have hx0 := L.pow.ne_zero _ _ hbase
    first
    | (obtain ⟨j, hj⟩ := hc.1; rw [hj]; exact L.pow.int_defined _ _ hx0)
    | grind

theorem rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower rubi01_01_03_01Version4_16Rule001XPowerRewriting.offCutComplex.head! integralCoordinateEnv (-1) := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals
    integral_cut_point_values [rubi01_01_03_01Version4_16Rule001XPowerRewritingIntegralXPower, rubi01_01_03_01Version4_16Rule001XPowerRewriting] <;>
      norm_num [integralCoordinateEnv, intValue?_eq_some_iff, Complex.cpow_natCast, Complex.cpow_intCast]
  all_goals
    repeat' apply And.intro
  · exact ⟨3, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨1, by norm_num⟩

end OSR.Rubi
