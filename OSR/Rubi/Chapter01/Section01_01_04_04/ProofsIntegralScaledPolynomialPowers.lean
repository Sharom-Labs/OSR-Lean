module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.IntegralScaledPolynomialInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.IntegralScaledMonomial
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Monomial normalization with polynomial factors at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The scaled monomial can be pulled out on the negative axis at integral order. -/
def rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads, rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "m" = m, env "n" = n, env "p" =
      p at *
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
def rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads, rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "m" = m, env "n" = n, env "p" =
      p at *
  have hm := hc
  have h : P.powDefined (c * x) m := by grind
  have hx := L.proportional_pow_defined_of_int hm h (show c * x = c * x from rfl)
  have hcx := L.pow.ne_zero _ _ h
  have c0 := left_ne_zero_of_mul hcx
  have x0 := right_ne_zero_of_mul hcx
  have hx0 := L.pow_ne hx
  refine ⟨by grind, by grind, by ring, ?_⟩
  field_simp

/-- The scaled monomial can be pulled out on the negative axis at integral order. -/
def rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower : CalculusRule :=
  { rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads : List HeadSemantics := rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads

theorem rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower.heads, rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "m" = m, env "n" = n, env "p" =
      p at *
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

theorem rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.offCutComplex.head! scaledPolynomialEnv (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
    norm_num [scaledPolynomialEnv, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [scaled_polynomial_sample_near (f := fun z => 3 * z + z) (by fun_prop) (by norm_num)] with z ⟨hz, hf⟩
    integral_cut_point_values [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
    norm_num [scaledPolynomialEnv, Complex.cpow_two, Function.update]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    grind
  · integral_cut_point_values [rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_01_04_04Rule008XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]

theorem rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.offCutComplex.head! scaledPolynomialEnv (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
    norm_num [scaledPolynomialEnv, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [scaled_polynomial_sample_near (f := fun z => 3 * z + z) (by fun_prop) (by norm_num)] with z ⟨hz, hf⟩
    integral_cut_point_values [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
    norm_num [scaledPolynomialEnv, Complex.cpow_two, Function.update]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    grind
  · integral_cut_point_values [rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_01_04_04Rule009XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]

theorem rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting.offCutComplex.head! scaledPolynomialEnv (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
    norm_num [scaledPolynomialEnv, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [scaled_polynomial_sample_near (f := fun z => 3 * z + z) (by fun_prop) (by norm_num)] with z ⟨hz, hf⟩
    integral_cut_point_values [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]
    norm_num [scaledPolynomialEnv, Complex.cpow_two, Function.update]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    grind
  · integral_cut_point_values [rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewritingIntegralXPower, rubi01_01_04_04Rule003XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumRewriting]

end OSR.Rubi
