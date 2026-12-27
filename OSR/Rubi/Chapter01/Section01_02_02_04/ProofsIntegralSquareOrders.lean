module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralSquareInstances
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-! # Completed-square reductions at half-integral orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At a half-integral order the new square base has an integral exponent. -/
def rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with
    id := "integration.rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads

theorem rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.heads rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder.heads, rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨⟨order, hn⟩, ⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) p := by grind
  have e0 : (c) * ((a + (b * (x) ^ 2)) + (c * (x) ^ 4)) = (((b * (2)⁻¹) + (c * (x) ^ 2))) ^ 2 := by
      grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (K := K) ⟨j, hj⟩ ⟨order, hn⟩ h1 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (2 * x ^ 1 * 1)) + (c * (4 * x ^ 3 * 1))))
      (w' := (c * (2 * x ^ 1 * 1))) u0 w0 e0 (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination ((PowerExtension.complexWithHeads E).pow ((f * x)) (m)) * ((PowerExtension.complexWithHeads E).pow ((d + (e * (x) ^ 2))) (q)) * h5

theorem rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder_instance : IntegralSquareInstance rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting.offCutComplex.head! Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · integral_square_values [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder, rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]
  · have hp : ∀ᶠ t : ℂ in 𝓝 Complex.I, t ^ 4 ∈ Complex.slitPlane :=
      (show Continuous fun t : ℂ => t ^ 4 by fun_prop).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by simp [show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num, Complex.mem_slitPlane_iff]))
    have h₀ : ∀ᶠ t : ℂ in 𝓝 Complex.I, t ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [hp, h₀] with t hp h₀
    integral_square_values [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder, rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]
    simp [Complex.cpow_ofNat, Complex.mem_slitPlane_iff] at hp ⊢
    have h₂ : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩

    grind
  · integral_square_values [rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingIntegralSquareOrder, rubi01_02_02_04Version4_16Rule008XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting]

end OSR.Rubi
