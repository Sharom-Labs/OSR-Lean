module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
public import OSR.Toolkit.IntegralScaledPolynomialInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Monomial normalization with polynomial factors at integral order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The scaled monomial can be pulled out on the negative axis at integral order. -/
def rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower : CalculusRule :=
  { rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower"
    conditions := .int (.var "m") :: rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower.heads : List HeadSemantics := rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower.heads rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower.heads, rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower] at hc hF ⊢
  slope_values [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "n2"
      = n2, env "p" = p at *
  obtain ⟨hm, q1⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have h : P.powDefined (d * x) m := by grind
  have hx := L.proportional_pow_defined_of_int hm h (show d * x = d * x from rfl)
  have hcx := L.pow.ne_zero _ _ h
  have c0 := left_ne_zero_of_mul hcx
  have x0 := right_ne_zero_of_mul hcx
  have hx0 := L.pow_ne hx
  refine ⟨by grind, by grind, by ring, ?_⟩
  field_simp

theorem rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower_instance :
    IntegralCutPointInstance rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting.offCutComplex.head! scaledPolynomialEnv (-2) := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower, rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting]
    norm_num [scaledPolynomialEnv, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [scaled_polynomial_sample_near (f := fun z => 3 + z + z ^ 2) (by fun_prop) (by norm_num)] with z ⟨hz, hf⟩
    integral_cut_point_values [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower, rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting]
    norm_num [scaledPolynomialEnv, Complex.cpow_two, Function.update]
    have hi : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
    have hi2 : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    grind
  · integral_cut_point_values [rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewritingIntegralXPower, rubi01_02_03_06Rule006XPowerTimesPolynomialInXPowerTimesTrinomialPowerRewriting]

end OSR.Rubi
