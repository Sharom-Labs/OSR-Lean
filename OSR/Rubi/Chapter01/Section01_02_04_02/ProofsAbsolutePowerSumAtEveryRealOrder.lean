module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_02_04_01.ProofsAbsolutePowerSumAtEveryRealOrder
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

/-! # Absolute normalization on the real power domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The real sign of the full base is locally constant wherever its source power exists. -/
def rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingCorrectedAtEveryRealOrder : CalculusRule :=
  { rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingCorrected with
    id := "integration.rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingCorrectedAtEveryRealOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.2 (d x)^m (a x^q+b x^n+c x^(2 n-q))^p:20"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))] }

theorem rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingCorrectedAtEveryRealOrder_holds_real :
    rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingCorrectedAtEveryRealOrder.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_factor_values (by decide) fun env hc t ht => ?_
  slope_values [rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingCorrectedAtEveryRealOrder] at hc ht ⊢
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi01_02_04_02Rule020XPowerTimesPowerOfXPowerSumRewritingCorrected] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "q" = q, env "n" = n, env "r" = r at *
  obtain rfl := hc
  simp only [real_pow_defined_iff, Toolkit.real_pow_eq, real_interpretation_abs_eq,
    real_abs_defined, true_and, and_true] at ht ⊢
  let Q (x : ℝ) := a*x^q + b*x^n + c*x^(2*n + -1*q)
  obtain ⟨-, ⟨⟨hqT, hnT⟩, hrT⟩, hpT⟩ := ht
  have K := PowerDerivativeLaws.real
  have hcont : ContinuousAt Q t :=
    (((K.hasDerivAt_pow_div hqT).const_mul a).add ((K.hasDerivAt_pow_div hnT).const_mul b)).add
      ((K.hasDerivAt_pow_div hrT).const_mul c) |>.continuousAt
  let S := if 0 < Q t then 1 else (-1 : ℝ) ^ p
  refine ⟨S, ?_⟩
  filter_upwards [abs_power_sum_sign_near hcont (ne_zero_of_rpow_defined hpT)] with x hxS hF
  obtain ⟨hm, ⟨⟨hq, hn⟩, hr⟩, hp⟩ := hF
  obtain ⟨h1, h2, v0, mag⟩ := abs_power_sum_magnitude a b c x q n p hq hn (ne_zero_of_rpow_defined hp)
  have hx := abs_pos.2 (ne_zero_of_rpow_defined hq)
  have hv := abs_pos.2 v0
  have hd := mul_ne_zero (Real.rpow_pos_of_pos hx (p*q)).ne' (Real.rpow_pos_of_pos hv p).ne'
  have hs := abs_power_sum_signed_rpow hp
  change Q x ^ p = (if 0 < Q x then 1 else (-1 : ℝ) ^ p) * |Q x| ^ p at hs
  rw [if_congr hxS rfl rfl, ← mag] at hs
  refine ⟨⟨⟨hm, .inl hx⟩, ⟨h1, h2⟩, .inl hv⟩, ⟨⟨⟨⟨hq, hn⟩, hr⟩, hp⟩, ⟨.inl hx, ⟨h1, h2⟩, .inl hv⟩, hd⟩, ?_, ?_⟩
  · rw [show Q x ^ p = S * (|x| ^ (p*q) * |a + b*x^(n + -1*q) + c*x^(2*(n + -1*q))| ^ p) from hs]
    rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
  · rw [show Q x ^ p = S * (|x| ^ (p*q) * |a + b*x^(n + -1*q) + c*x^(2*(n + -1*q))| ^ p) from hs]
    ring

end OSR.Rubi
