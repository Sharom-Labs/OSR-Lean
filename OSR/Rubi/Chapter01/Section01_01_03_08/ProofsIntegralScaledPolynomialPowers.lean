module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.IntegralScaledPolynomialInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralScaledMonomial
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Monomial normalization with polynomial factors at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The scaled monomial can be pulled out on the negative axis at integral order. -/
def rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting with
    id := "integration.rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.heads

theorem rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower.heads rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower.heads, rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨hm, _, j1, hj1⟩ := hc
  subst hj1
  have h : P.powDefined (c * x) m := by grind
  obtain ⟨hc, hu, hx, hx', hv⟩ := L.integral_scaled_monomial_shift hm h j1
  have hcx := L.pow.ne_zero _ _ h
  have c0 := left_ne_zero_of_mul hcx
  have x0 := right_ne_zero_of_mul hcx
  have hx0 := L.pow_ne hx
  refine ⟨by grind, by grind, by ring, ?_⟩
  rw [← hv]
  ring

/-- The scaled monomial can be pulled out on the negative axis at integral order. -/
def rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting with
    id := "integration.rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.heads

theorem rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower.heads rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower.heads, rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨hm, _, j1, hj1⟩ := hc
  subst hj1
  have h : P.powDefined (c * x) m := by grind
  obtain ⟨hc, hu, hx, hx', hv⟩ := L.integral_scaled_monomial_shift hm h j1
  have hcx := L.pow.ne_zero _ _ h
  have c0 := left_ne_zero_of_mul hcx
  have x0 := right_ne_zero_of_mul hcx
  have hx0 := L.pow_ne hx
  refine ⟨by grind, by grind, by ring, ?_⟩
  rw [← hv]
  ring

/-- The scaled monomial can be pulled out on the negative axis at integral order. -/
def rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting with
    id := "integration.rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.heads

theorem rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower.heads rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower.heads, rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨hm, _, j1, hj1⟩ := hc
  subst hj1
  have h : P.powDefined (c * x) m := by grind
  obtain ⟨hc, hu, hx, hx', hv⟩ := L.integral_scaled_monomial_shift hm h j1
  have hcx := L.pow.ne_zero _ _ h
  have c0 := left_ne_zero_of_mul hcx
  have x0 := right_ne_zero_of_mul hcx
  have hx0 := L.pow_ne hx
  refine ⟨by grind, by grind, by ring, ?_⟩
  rw [← hv]
  ring

theorem rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.offCutComplex.head! scaledPolynomialEnv (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower, rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]
    norm_num [scaledPolynomialEnv, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [scaled_polynomial_sample_near (f := fun z => 3 + z) (by fun_prop) (by norm_num)] with z ⟨hz, hf⟩
    integral_cut_point_values [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower, rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]
    norm_num [scaledPolynomialEnv, Complex.cpow_two, Function.update]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    grind
  · integral_cut_point_values [rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower, rubi01_01_03_08Rule007XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]

theorem rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting.offCutComplex.head! scaledPolynomialEnv (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower, rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting]
    norm_num [scaledPolynomialEnv, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [scaled_polynomial_sample_near (f := fun z => 3 + z) (by fun_prop) (by norm_num)] with z ⟨hz, hf⟩
    integral_cut_point_values [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower, rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting]
    norm_num [scaledPolynomialEnv, Complex.cpow_two, Function.update]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    grind
  · integral_cut_point_values [rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewritingIntegralXPower, rubi01_01_03_08Rule025XPowerTimesPolynomialTimesBinomialPowerRewriting]

theorem rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting.offCutComplex.head! scaledPolynomialEnv (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower, rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]
    norm_num [scaledPolynomialEnv, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [scaled_polynomial_sample_near (f := fun z => 3 + z) (by fun_prop) (by norm_num)] with z ⟨hz, hf⟩
    integral_cut_point_values [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower, rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]
    norm_num [scaledPolynomialEnv, Complex.cpow_two, Function.update]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    grind
  · integral_cut_point_values [rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewritingIntegralXPower, rubi01_01_03_08Rule027XPowerTimesPolynomialInXPowerTimesBinomialPowerRewriting]

end OSR.Rubi
