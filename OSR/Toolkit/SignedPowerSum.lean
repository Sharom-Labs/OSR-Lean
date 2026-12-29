module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Signed absolute normalization for a three-term real power sum -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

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

end OSR.Toolkit
