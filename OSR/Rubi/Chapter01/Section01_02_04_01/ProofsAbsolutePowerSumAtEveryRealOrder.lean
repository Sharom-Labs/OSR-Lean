module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_01.StatedAbsoluteValues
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

/-- On a nonzero real power domain, the absolute value accounts for the magnitude;
only the sign of the base is needed to restore the written power. -/
theorem abs_power_sum_signed_rpow {z p : ℝ}
    (h : 0 < z ∨ z ≠ 0 ∧ ∃ k : ℤ, p = k) :
    z ^ p = (if 0 < z then 1 else (-1 : ℝ) ^ p) * |z| ^ p := by
  rcases h with hp | ⟨h0, hi⟩
  · simp [hp, abs_of_pos hp]
  · by_cases hp : 0 < z
    · simp [hp, abs_of_pos hp]
    · rw [ite_eq_right hp, ← RealRule.mul_rpow_of_int_exponent hi,
        abs_of_neg (lt_of_le_of_ne (le_of_not_gt hp) h0)]
      congr 1
      ring

/-- The absolute magnitude splits on the domain of the source powers. -/
theorem abs_power_sum_magnitude (a b c x q n p : ℝ)
    (hq : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, q = k)
    (hn : 0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n = k)
    (hQ : a * x ^ q + b * x ^ n + c * x ^ (2*n + -1*q) ≠ 0) :
    let V := a + b*x^(n + -1*q) + c*x^(2*(n + -1*q))
    (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, n + -1*q = k) ∧
    (0 < x ∨ x ≠ 0 ∧ ∃ k : ℤ, 2*(n + -1*q) = k) ∧ V ≠ 0 ∧
    |x| ^ (p*q) * |V| ^ p = |a*x^q + b*x^n + c*x^(2*n + -1*q)| ^ p := by
  obtain ⟨h1, e1⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := n + -1*q) hn hq 1 (-1) 0 (by push_cast; ring)
  obtain ⟨-, e2⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2*n + -1*q) hn hq 2 (-1) 0 (by push_cast; ring)
  obtain ⟨h3, e3⟩ := rpow_eq_rpow_mul_rpow_mul_zpow (y := 2*(n + -1*q)) hn hq 2 (-2) 0 (by push_cast; ring)
  simp only [zpow_zero, mul_one, zpow_one, zpow_neg, zpow_ofNat, Int.reduceNeg] at e1 e2 e3
  let V := a + b*x^(n + -1*q) + c*x^(2*(n + -1*q))
  have xq := rpow_ne_zero_of_defined hq
  have he : a*x^q + b*x^n + c*x^(2*n + -1*q) = x^q * V := by
    dsimp [V]
    rw [e1, e2, e3]
    field_simp
    <;> ring
  have hv : V ≠ 0 := fun h => hQ (by rw [he, h, mul_zero])
  have hx := ne_zero_of_rpow_defined hq
  refine ⟨h1, h3, hv, ?_⟩
  rw [abs_rpow_eq_exp hx, abs_rpow_eq_exp hv, abs_rpow_eq_exp hQ, ← Real.exp_add,
    he, Real.log_mul xq hv, log_rpow_of_defined hq]
  congr 1
  ring

/-- Continuity of the full base preserves its nonzero sign near a source point. -/
theorem abs_power_sum_sign_near {Q : ℝ → ℝ} {t : ℝ}
    (hc : ContinuousAt Q t) (h0 : Q t ≠ 0) : ∀ᶠ x in 𝓝 t, (0 < Q x ↔ 0 < Q t) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · filter_upwards [hc.eventually_lt continuousAt_const h] with x hx
    simp [not_lt_of_ge hx.le, not_lt_of_ge h.le]
  · filter_upwards [continuousAt_const.eventually_lt hc h] with x hx
    simp [hx, h]

/-- The real sign of the full base is locally constant wherever its source power exists. -/
def rubi01_02_04_01Rule008PowerOfXPowerSumRewritingCorrectedAtEveryRealOrder : CalculusRule :=
  { rubi01_02_04_01Rule008PowerOfXPowerSumRewritingCorrected with
    id := "integration.rubi01_02_04_01Rule008PowerOfXPowerSumRewritingCorrectedAtEveryRealOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.4 Improper/1.2.4.1 (a x^q+b x^n+c x^(2 n-q))^p:8"
    conditions := [.eq (.var "r") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.var "q")))] }

theorem rubi01_02_04_01Rule008PowerOfXPowerSumRewritingCorrectedAtEveryRealOrder_holds_real :
    rubi01_02_04_01Rule008PowerOfXPowerSumRewritingCorrectedAtEveryRealOrder.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_factor_values (by decide) fun env hc t ht => ?_
  slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingCorrectedAtEveryRealOrder] at hc ht ⊢
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi01_02_04_01Rule008PowerOfXPowerSumRewritingCorrected] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "q" = q, env "n" = n, env "r" = r at *
  obtain rfl := hc
  simp only [real_pow_defined_iff, Toolkit.real_pow_eq, real_interpretation_abs_eq,
    real_abs_defined, true_and, and_true] at ht ⊢
  let Q (x : ℝ) := a*x^q + b*x^n + c*x^(2*n + -1*q)
  obtain ⟨⟨⟨hqT, hnT⟩, hrT⟩, hpT⟩ := ht
  have K := PowerDerivativeLaws.real
  have hcont : ContinuousAt Q t :=
    (((K.hasDerivAt_pow_div hqT).const_mul a).add ((K.hasDerivAt_pow_div hnT).const_mul b)).add
      ((K.hasDerivAt_pow_div hrT).const_mul c) |>.continuousAt
  let S := if 0 < Q t then 1 else (-1 : ℝ) ^ p
  refine ⟨S, ?_⟩
  filter_upwards [abs_power_sum_sign_near hcont (ne_zero_of_rpow_defined hpT)] with x hxS hF
  obtain ⟨⟨⟨hq, hn⟩, hr⟩, hp⟩ := hF
  obtain ⟨h1, h2, v0, mag⟩ := abs_power_sum_magnitude a b c x q n p hq hn (ne_zero_of_rpow_defined hp)
  have hx := abs_pos.2 (ne_zero_of_rpow_defined hq)
  have hv := abs_pos.2 v0
  have hd := mul_ne_zero (Real.rpow_pos_of_pos hx (p*q)).ne' (Real.rpow_pos_of_pos hv p).ne'
  have hs := abs_power_sum_signed_rpow hp
  change Q x ^ p = (if 0 < Q x then 1 else (-1 : ℝ) ^ p) * |Q x| ^ p at hs
  rw [if_congr hxS rfl rfl, ← mag] at hs
  refine ⟨⟨.inl hx, ⟨h1, h2⟩, .inl hv⟩, ⟨⟨⟨⟨hq, hn⟩, hr⟩, hp⟩, ⟨.inl hx, ⟨h1, h2⟩, .inl hv⟩, hd⟩, ?_, ?_⟩
  · rw [show Q x ^ p = S * (|x| ^ (p*q) * |a + b*x^(n + -1*q) + c*x^(2*(n + -1*q))| ^ p) from hs]
    rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
  · rw [show Q x ^ p = S * (|x| ^ (p*q) * |a + b*x^(n + -1*q) + c*x^(2*(n + -1*q))| ^ p) from hs] <;> ring

end OSR.Rubi
