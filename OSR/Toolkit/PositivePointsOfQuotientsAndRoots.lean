module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.GDelta.MetrizableSpace
import OSR.Core.FractionalEntry
import OSR.Toolkit.PositivePointsOfProducts

/-!
# Points `x > 0` where a power of a quotient or the reciprocal of a sum with a root has a value

This continues `PositivePoints`:

* `exists_pos_near_of_real_quotient`: for `(e (a + b x^n)/(c + d x^n))^p`;
* `exists_pos_near_of_real_sqrt_sum`: for `1/(c + d x^n + e √(a + b x^n))`.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- If `(e (a + b t^n)/(c + d t^n))^p` has a value at some `t`, it has one near some `v > 0`. If `p` and `n/2` are no integers but `n` is one, `e a c` or `e b d` must be positive. -/
theorem exists_pos_near_of_real_quotient {a b c d e n p t : ℝ} (hx : (∃ i : ℤ, p = i) ∨ (¬∃ i : ℤ, n = i) ∨ (∃ i : ℤ, n * 2⁻¹ = i) ∨ 0 < e * a * c ∨ 0 < e * b * d)
    (ht : 0 < t ∨ t ≠ 0 ∧ ∃ i : ℤ, n = i) (h1 : c + d * t ^ n ≠ 0)
    (h2 : 0 < e * (a + b * t ^ n) * (c + d * t ^ n)⁻¹ ∨ e * (a + b * t ^ n) * (c + d * t ^ n)⁻¹ ≠ 0 ∧ ∃ i : ℤ, p = i) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ c + d * v ^ n ≠ 0 ∧ (0 < e * (a + b * v ^ n) * (c + d * v ^ n)⁻¹ ∨ e * (a + b * v ^ n) * (c + d * v ^ n)⁻¹ ≠ 0 ∧ ∃ i : ℤ, p = i) := by
  rcases eq_or_ne n 0 with rfl | n0
  · simp only [Real.rpow_zero] at h1 h2 ⊢
    exact ⟨1, (lt_mem_nhds one_pos).mono fun v hv => ⟨hv, h1, h2⟩⟩
  refine exists_pos_near_of_pos_value n0 (G := fun y => c + d * y ≠ 0 ∧ (0 < e * (a + b * y) * (c + d * y)⁻¹ ∨ e * (a + b * y) * (c + d * y)⁻¹ ≠ 0 ∧ ∃ i : ℤ, p = i)) ?_
  suffices key : ∃ z : ℝ, 0 < z ∧ c + d * z ≠ 0 ∧ (0 < e * (a + b * z) * (c + d * z)⁻¹ ∨ e * (a + b * z) * (c + d * z)⁻¹ ≠ 0 ∧ ∃ i : ℤ, p = i) by
    obtain ⟨z, z0, k1, k2⟩ := key
    have hc : ContinuousAt (fun y : ℝ => c + d * y) z := by fun_prop
    have hc' : ContinuousAt (fun y : ℝ => e * (a + b * y)) z := by fun_prop
    exact ⟨z, z0, (hc.eventually_ne k1).and (eventually_real_base (f := fun y => e * (a + b * y) * (c + d * y)⁻¹) (hc'.mul (hc.inv₀ k1)) k2)⟩
  have small : ∀ {a b c d : ℝ}, 0 < e * a * c → ∃ w : ℝ, 0 < w ∧ c + d * w ≠ 0 ∧ 0 < e * (a + b * w) * (c + d * w)⁻¹ := fun {a b c d} h => by
    have c0 : c ≠ 0 := right_ne_zero_of_mul h.ne'
    have hc : ContinuousAt (fun y : ℝ => c + d * y) 0 := by fun_prop
    have k1 : ∀ᶠ y in 𝓝 (0 : ℝ), c + d * y ≠ 0 := hc.eventually_ne (by simpa using c0)
    have k2 : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < e * (a + b * y) * (c + d * y) := by
      have : ContinuousAt (fun y : ℝ => e * (a + b * y) * (c + d * y)) 0 := by fun_prop
      exact this.eventually (lt_mem_nhds (by simpa using h))
    obtain ⟨w, w0, k3, k4⟩ := ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y from self_mem_nhdsWithin).and ((k1.and k2).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨w, w0, k3, ?_⟩
    rw [show e * (a + b * w) * (c + d * w)⁻¹ = e * (a + b * w) * (c + d * w) * ((c + d * w)⁻¹) ^ 2 by field_simp]
    exact mul_pos k4 (by positivity)
  rcases rpow_pos_or_neg_of_odd ht with hz | ⟨hz, hn, hn2⟩
  · exact ⟨_, hz, h1, h2⟩
  rcases hx with hi | h | h | h | h
  · have h3 : e * (a + b * t ^ n) * (c + d * t ^ n)⁻¹ ≠ 0 := h2.elim (fun h => h.ne') fun h => h.1
    have h4 := left_ne_zero_of_mul h3
    have k1 := eventually_nhdsGT_real_binomial (q := 0) hz (.inl ⟨0, by simp⟩) (.inr ⟨h1, 0, by simp⟩)
    have k2 := eventually_nhdsGT_real_binomial (q := 0) hz (.inl ⟨0, by simp⟩) (.inr ⟨right_ne_zero_of_mul h4, 0, by simp⟩)
    obtain ⟨z, z0, k3, k4⟩ := ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y from self_mem_nhdsWithin).and (k1.and k2)).exists
    have k5 := k3.elim (fun h => h.ne') fun h => h.1
    exact ⟨z, z0, k5, .inr ⟨mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul h4) (k4.elim (fun h => h.ne') fun h => h.1)) (inv_ne_zero k5), hi⟩⟩
  · exact absurd hn h
  · exact absurd h hn2
  · obtain ⟨z, z0, k1, k2⟩ := small (b := b) (d := d) h
    exact ⟨z, z0, k1, .inl k2⟩
  · obtain ⟨w, w0, k1, k2⟩ := small (b := a) (d := c) h
    have e1 : c + d * w⁻¹ = w⁻¹ * (d + c * w) := by field_simp; ring
    have e2 : a + b * w⁻¹ = w⁻¹ * (b + a * w) := by field_simp; ring
    refine ⟨w⁻¹, inv_pos.2 w0, e1 ▸ mul_ne_zero (inv_ne_zero w0.ne') k1, .inl ?_⟩
    rw [e1, e2, show e * (w⁻¹ * (b + a * w)) * (w⁻¹ * (d + c * w))⁻¹ = e * (b + a * w) * (d + c * w)⁻¹ by field_simp]
    exact k2

/-- If `c + d t^n + e √(a + b t^n)` is not zero at some `t`, it is not zero near some `v > 0` with `a + b v^n ≥ 0`, provided that `a` or `b` is positive. -/
theorem exists_pos_near_of_real_sqrt_sum {a b c d e n t : ℝ} (n0 : n ≠ 0) (hab : 0 < a ∨ 0 < b) (h : c + d * t ^ n + e * √(a + b * t ^ n) ≠ 0) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ 0 ≤ a + b * v ^ n ∧ c + d * v ^ n + e * √(a + b * v ^ n) ≠ 0 := by
  refine exists_pos_near_of_pos_value n0 (G := fun y => 0 ≤ a + b * y ∧ c + d * y + e * √(a + b * y) ≠ 0) ?_
  suffices key : ∃ z : ℝ, 0 < z ∧ 0 < a + b * z ∧ c + d * z + e * √(a + b * z) ≠ 0 by
    obtain ⟨z, z0, k1, k2⟩ := key
    have h1 : ContinuousAt (fun y : ℝ => a + b * y) z := by fun_prop
    have h2 : ContinuousAt (fun y : ℝ => c + d * y + e * √(a + b * y)) z := by fun_prop
    exact ⟨z, z0, ((h1.eventually (lt_mem_nhds k1)).mono fun y h => h.le).and (h2.eventually_ne k2)⟩
  -- three points in arithmetic progression are enough
  obtain ⟨w, w0, p1, p2, p3⟩ : ∃ w : ℝ, 0 < w ∧ 0 < a + b * w ∧ 0 < a + b * (2 * w) ∧ 0 < a + b * (3 * w) := by
    rcases hab with ha | hb
    · have e1 : a / (3 * (|b| + 1)) * (3 * (|b| + 1)) = a := by field_simp
      have w0 : 0 < a / (3 * (|b| + 1)) := by positivity
      generalize a / (3 * (|b| + 1)) = w at e1 w0
      have h1 := mul_le_mul_of_nonneg_right (neg_abs_le b) w0.le
      exact ⟨w, w0, by nlinarith [abs_nonneg b], by nlinarith [abs_nonneg b], by nlinarith [abs_nonneg b]⟩
    · have e1 : b * ((|a| + 1) / b) = |a| + 1 := by field_simp
      have w0 : 0 < (|a| + 1) / b := by positivity
      generalize (|a| + 1) / b = w at e1 w0
      have h1 := neg_abs_le a
      have h2 := abs_nonneg a
      exact ⟨w, w0, by linarith, by nlinarith, by nlinarith⟩
  by_contra hh
  push Not at hh
  have q1 := hh w w0 p1
  have q2 := hh (2 * w) (by linarith) p2
  have q3 := hh (3 * w) (by linarith) p3
  have r1 := Real.sq_sqrt p1.le
  have r2 := Real.sq_sqrt p2.le
  have r3 := Real.sq_sqrt p3.le
  have s1 : (c + d * w) ^ 2 = e ^ 2 * (a + b * w) := by rw [← r1, eq_neg_of_add_eq_zero_left q1]; ring
  have s2 : (c + d * (2 * w)) ^ 2 = e ^ 2 * (a + b * (2 * w)) := by rw [← r2, eq_neg_of_add_eq_zero_left q2]; ring
  have s3 : (c + d * (3 * w)) ^ 2 = e ^ 2 * (a + b * (3 * w)) := by rw [← r3, eq_neg_of_add_eq_zero_left q3]; ring
  have d0 : d = 0 := by
    have : (d * w) ^ 2 = 0 := by linear_combination (s1 - 2 * s2 + s3) / 2
    exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).resolve_right w0.ne'
  subst d0
  rcases eq_or_ne e 0 with rfl | e0
  · exact h (by linarith)
  have b0 : b = 0 := by
    have e1 : √(a + b * w) = √(a + b * (2 * w)) := mul_left_cancel₀ e0 (by linarith)
    have e2 : a + b * w = a + b * (2 * w) := by rw [← r1, ← r2, e1]
    exact (mul_eq_zero.1 (show b * w = 0 by linarith)).resolve_right w0.ne'
  subst b0
  exact h (by simpa using q1)

end OSR.Toolkit
