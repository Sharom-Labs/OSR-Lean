module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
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
def rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions
    offCutComplex := [] }

noncomputable def rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder.heads : List HeadSemantics := rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads

theorem rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder.heads rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder.heads, rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder] at hc hF ⊢
  slope_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = K at *
  obtain ⟨⟨order, hn⟩, ⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  have hx : (PowerExtension.complexWithHeads E).powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : (PowerExtension.complexWithHeads E).pow x (2 * n + -1) = (PowerExtension.complexWithHeads E).pow x n * (PowerExtension.complexWithHeads E).pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have h1 : (PowerExtension.complexWithHeads E).powDefined ((a + (b * (PowerExtension.complexWithHeads E).pow (x) (n))) + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) p := by grind
  have e0 : (c) * ((a + (b * (PowerExtension.complexWithHeads E).pow (x) (n))) + (c * (PowerExtension.complexWithHeads E).pow (x) ((2 * n)))) =
      (((b * (2)⁻¹) + (c * (PowerExtension.complexWithHeads E).pow (x) (n)))) ^ 2 := by grind
  obtain ⟨u0, w0, d1, d2, d3, d4, h5⟩ := L.pow_eq_pow_div_scaled_square_pow_mul (K := K) ⟨j, hj⟩ ⟨order, hn⟩ h1 (by grind) e0
  have l := logarithmic_derivative_of_eq_const_mul_sq (u' := ((b * (n * (PowerExtension.complexWithHeads E).pow x (n + -1))) +
      (c * ((2 * n) * (PowerExtension.complexWithHeads E).pow x ((2 * n) + -1))))) (w' := (c * (n * (PowerExtension.complexWithHeads E).pow x (n + -1)))) u0 w0 e0 (by
    simp only [x2, hx2]
    generalize (PowerExtension.complexWithHeads E).pow x n = y, (PowerExtension.complexWithHeads E).pow x (n + -1) = y' at *
    clear * - q2 q3 q4
    grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · linear_combination ((PowerExtension.complexWithHeads E).pow ((f * x)) (m)) * ((PowerExtension.complexWithHeads E).pow ((d + (e * (PowerExtension.complexWithHeads E).pow (x) (n)))) (q)) * h5

theorem rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder_instance : IntegralSquareInstance rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.offCutComplex.head! Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · integral_square_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder, rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
  · have hp : ∀ᶠ t : ℂ in 𝓝 Complex.I, t ^ 4 ∈ Complex.slitPlane :=
      (show Continuous fun t : ℂ => t ^ 4 by fun_prop).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by simp [show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num, Complex.mem_slitPlane_iff]))
    have h₀ : ∀ᶠ t : ℂ in 𝓝 Complex.I, t ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    filter_upwards [hp, h₀] with t hp h₀
    integral_square_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder, rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
    simp [Complex.cpow_ofNat, Complex.mem_slitPlane_iff] at hp ⊢
    have h₂ : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
    have h₄ : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩


    grind
  · integral_square_values [rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIntegralSquareOrder, rubi01_02_03_04Version4_16Rule012XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]

end OSR.Rubi
