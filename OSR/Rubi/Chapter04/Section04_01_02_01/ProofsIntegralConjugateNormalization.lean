module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Cut-free square normalization at integral extracted orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At integral extracted orders the square normalization needs no slit tests. -/
def rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting with
    id := "integration.rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder"
    offCutComplex := []
    conditions := [.int (.var "m"), .int (.fn "k" (.args [.var "m"])),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
      .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

noncomputable def rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder.heads rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder.heads, rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder] at hc hF ⊢
  slope_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n at *
  obtain ⟨hm, ⟨k0, j, hj⟩, q1, q2⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  generalize I.ext.fn "k" [m] = K at *
  subst hj
  have a0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by
      have : b ^ 2 = 0 := by rw [ha] at q2; linear_combination -q2
      exact (mul_eq_zero.mp (by simpa only [pow_two] using this)).elim id id
    exact L.pow.ne_zero _ _ h1 (by simp [ha, hb])
  have s := L.fn.sq (e + f * x)
  have q3 : a * c + b * d = 0 := mul_left_cancel₀ a0 (by linear_combination c * q2 + b * q1)
  have eq : (a + b * (I.sin (e + f * x))) * (c + d * (I.sin (e + f * x))) = a * c *
      (I.cos (e + f * x)) ^ 2 := by
    linear_combination (I.sin (e + f * x)) * q1 + (I.sin (e + f * x)) ^ 2 * q3 - a * c * s
  have c0 : c ≠ 0 := by
    intro hc
    have hv : c + d * I.sin (e + f * x) = 0 := by
      have hm0 : (a + b * I.sin (e + f*x)) * (c + d * I.sin (e + f*x)) = 0 := by
        rw [eq, hc]
        simp
      exact (mul_eq_zero.mp hm0).resolve_left (L.pow.ne_zero _ _ h1)
    exact L.pow.ne_zero _ _ h2 hv
  have z2 := (show P.powDefined (c + d * I.sin (e + f*x)) m from by
    obtain ⟨z, rfl⟩ := hm
    exact L.pow.int_defined _ _ (L.pow.ne_zero _ _ h2))
  have h2m : ∃ z : ℤ, 2*m = z := by
    obtain ⟨z, hz⟩ := hm
    exact ⟨2*z, by push_cast; rw [hz]⟩
  have w0' : (I.cos (e + f*x)) ≠ 0 := by
    intro hw
    exact mul_ne_zero (L.pow.ne_zero _ _ h1) (L.pow.ne_zero _ _ h2) (by rw [eq, hw]; simp)
  have z1 : P.powDefined (I.cos (e + f*x)) (2*m) := by
    obtain ⟨z, hz⟩ := h2m
    rw [hz]
    exact L.pow.int_defined _ _ (w0')
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, e1⟩ := L.conjugate_pow_mul_eq_of_product_eq_square (K := (j : ℂ)) rfl h1 z2
    (w := (I.cos (e + f * x))) (c := a * c) (fun _ => z1) (by simp [*]) (by
      exact eq)
  have w1 : (I.cos (e + f * x)) ≠ 0 := by simp_all
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * (j : ℂ)) u0 v0 eq.symm (u' := b * ((I.cos (e + f * x)) * f))
    (v' := d * ((I.cos (e + f * x)) * f)) (z' := a * c *
      (2 * (I.cos (e + f * x)) * (-(I.sin (e + f * x)) * f))) (by
      linear_combination -(I.cos (e + f * x)) * f * q1 - 2 * (I.cos (e + f * x)) *
        (I.sin (e + f * x)) * f * q3)
  have l2 : a * c * (2 * (I.cos (e + f * x)) * (-(I.sin (e + f * x)) * f)) *
      (a * c * (I.cos (e + f * x)) ^ 2)⁻¹ =
      2 * (-(I.sin (e + f * x)) * f * ((I.cos (e + f * x)))⁻¹) := by field_simp
  rw [l2] at l
  obtain ⟨d5, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (n + -1 * m) h2 z2 (by push_cast; ring)
  have i1 := L.pow.int_defined a j a0
  have i2 := L.pow.int_defined c j c0
  have n1 := L.alg.ne_zero _ _ d4
  have n2 := L.alg.ne_zero _ _ z2
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [mul_zpow] at e1
  rw [e2, L.pow.pow_int, L.pow.pow_int]
  simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
  generalize P.pow ((I.cos (e + f * x))) (2 * (m + -1 * (j : ℂ))) = X1 at *
  generalize P.pow ((I.cos (e + f * x))) (2 * m) = X2 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) (m + -1 * (j : ℂ)) = X3 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) m = X4 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) n = X5 at *
  generalize P.pow (a + b * (I.sin (e + f * x))) (m + -1 * (j : ℂ)) = X6 at *
  generalize P.pow (a + b * (I.sin (e + f * x))) m = X7 at *
  field_simp
  linear_combination X5 * e1

noncomputable def integralSinePairSample (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ) - (Real.pi : ℂ) / 4 else if s = "b" || s = "c" || s = "d" then -1 else 1

theorem rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.offCutComplex.head! integralSinePairSample 0 := by
  apply integral_cut_point_instance_of_defined (by dsimp [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder]; analytic_power_expression)
  all_goals integral_cut_point_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder, rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting]
  all_goals norm_num [integralSinePairSample, intValue?_eq_some_iff]
  all_goals try exact ⟨1, Int.cast_one.symm⟩
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hlt : Real.sqrt (2 : ℝ) / 2 < 1 := by nlinarith
  have hne : (1 : ℂ) + -((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hn : (-1 : ℂ) + -((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · rw [Complex.sin_pi_sub, reciprocal_sample_sin]
    have ha : (1 : ℂ) + -(↑(Real.sqrt 2) / ↑(2 : ℝ)) ≠ 0 := by simpa only [Complex.ofReal_div] using hne
    have hb : (-1 : ℂ) + -(↑(Real.sqrt 2) / ↑(2 : ℝ)) ≠ 0 := by simpa only [Complex.ofReal_div] using hn
    exact ⟨Or.inr ⟨ha, ⟨1, Int.cast_one.symm⟩⟩, Or.inr ⟨hb, ⟨1, Int.cast_one.symm⟩⟩⟩
  · rw [Complex.cos_pi_sub, reciprocal_sample_cos]
    norm_num
    positivity

/-- The same source instance also lies on the old linear-sine cut. -/
theorem rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder_linear_instance :
    IntegralCutPointInstance rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting.offCutComplex[1]! integralSinePairSample 0 := by
  obtain ⟨hc, hf, _⟩ := rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder_instance
  refine ⟨hc, hf, ?_⟩
  integral_cut_point_values [rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewritingIntegralNormalizedOrder, rubi04_01_02_01Rule012TwoPowersOfLinearInSinRewriting]
  norm_num [integralSinePairSample]
  rw [Complex.sin_pi_sub, reciprocal_sample_sin]
  norm_num
  linarith [Real.sqrt_nonneg 2]

end OSR.Rubi
