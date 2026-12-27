module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules013To022
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralScaledMonomial
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Rewritings with the coordinate cut removed at integral order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
set_option linter.unusedSimpArgs false

/-- The coordinate cut is unnecessary at an integral order of the new coordinate power. -/
def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower : CalculusRule :=
  { rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting with
    id := "integration.rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads

theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower.heads rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower.heads, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting] at hc hF ⊢
  generalize env "d" = d, env "m" = m at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨hm, ⟨hk, j, rfl⟩, _⟩ := hc
  have h : P.powDefined (d * x) m := by grind
  obtain ⟨hd, hu, hx, hx', hv⟩ := L.integral_scaled_monomial_shift hm h j
  have hdx := L.pow.ne_zero _ _ h
  have d0 := left_ne_zero_of_mul hdx
  have x0 := right_ne_zero_of_mul hdx
  have hx0 := L.pow_ne hx
  refine ⟨by grind, by grind, by ring, ?_⟩
  rw [← hv]
  ring

noncomputable def coordinateArccothEnv (s : String) : ℂ := if s = "b" || s = "n" then 0 else if s = "c" then 2 else 1

theorem rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.offCutComplex.head! coordinateArccothEnv (-1) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left 1
  · filter_upwards [continuous_id.continuousAt.eventually_ne (show (-1 : ℂ) ≠ 0 by norm_num)] with z hz
    change z ≠ 0 at hz
    integral_cut_point_values [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting]
    norm_num [coordinateArccothEnv, hz, Complex.cpow_natCast, intValue?_eq_some_iff]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inr ⟨0, by norm_num⟩⟩
  all_goals integral_cut_point_values [rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewritingIntegralXPower, rubi07_03_02Rule022XPowerTimesPowerOfLinearInArccothOfXPowerRewriting]
  norm_num [coordinateArccothEnv, Complex.cpow_natCast, Complex.cpow_intCast, intValue?_eq_some_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
