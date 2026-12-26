module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.GDelta.MetrizableSpace
import OSR.Core.FractionalEntry
import OSR.Toolkit.PositivePoints

/-!
# Points `x > 0` where a product of real powers of sums has a value

This continues `PositivePoints`, for more factors:

* `exists_pos_near_of_three_real_binomials`: for `(a + b x^n)^p (c + d x^n)^q (e + f x^n)^r`;
* `exists_pos_near_of_real_binomial_and_quadratic`: for `(d + e x^n)^q (a + b x^n + c x^(2 n))^p`. Here an odd integer `n` needs one more condition: `(1 - x)^(1/2) (x^2 - 1)^(1/2)` has a value only for `x < -1`.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- If an open condition holds at some `z > 0`, it holds for `v^n` near some `v > 0`. -/
theorem exists_pos_near_of_pos_value {n : ℝ} (n0 : n ≠ 0) {G : ℝ → Prop} (h : ∃ z : ℝ, 0 < z ∧ ∀ᶠ y in 𝓝 z, G y) : ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ G (v ^ n) := by
  obtain ⟨z, z0, hz⟩ := h
  have hs : 0 < z ^ n⁻¹ := Real.rpow_pos_of_pos z0 _
  have hc : ContinuousAt (fun v : ℝ => v ^ n) (z ^ n⁻¹) := Real.continuousAt_rpow_const _ n (.inl hs.ne')
  exact ⟨z ^ n⁻¹, (lt_mem_nhds hs).and (hc.eventually (by simpa only [Real.rpow_inv_rpow z0.le n0] using hz))⟩

/-- That a base has a value for its exponent is an open condition. -/
theorem eventually_real_base {f : ℝ → ℝ} {z q : ℝ} (hf : ContinuousAt f z) (h : 0 < f z ∨ f z ≠ 0 ∧ ∃ k : ℤ, q = k) :
    ∀ᶠ y in 𝓝 z, 0 < f y ∨ f y ≠ 0 ∧ ∃ k : ℤ, q = k :=
  h.elim (fun h => (hf.eventually (lt_mem_nhds h)).mono fun _ h => .inl h) fun h => (hf.eventually_ne h.1).mono fun _ h1 => .inr ⟨h1, h.2⟩

/-- A binomial with a positive coefficient that has a value at some `z < 0` has one for small positive numbers. -/
theorem eventually_nhdsGT_real_binomial {c d q z : ℝ} (hz : z < 0) (hq : (∃ k : ℤ, q = k) ∨ 0 < c ∨ 0 < d) (h : 0 < c + d * z ∨ c + d * z ≠ 0 ∧ ∃ k : ℤ, q = k) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < c + d * y ∨ c + d * y ≠ 0 ∧ ∃ k : ℤ, q = k := by
  have hc : ContinuousAt (fun y : ℝ => c + d * y) 0 := by fun_prop
  by_cases hi : ∃ k : ℤ, q = k
  · by_cases c0 : c = 0
    · subst c0
      have d0 : d ≠ 0 := by
        rintro rfl
        simp at h
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact .inr ⟨by simpa using ⟨d0, (Set.mem_Ioi.1 hy).ne'⟩, hi⟩
    · exact ((hc.eventually_ne (by simpa using c0)).filter_mono nhdsWithin_le_nhds).mono fun y hy => .inr ⟨hy, hi⟩
  · have h := h.resolve_right fun h => hi h.2
    have c0 : 0 < c := (hq.resolve_left hi).elim id fun hd => by nlinarith [mul_neg_of_pos_of_neg hd hz]
    exact ((hc.eventually (lt_mem_nhds (by simpa using c0))).filter_mono nhdsWithin_le_nhds).mono fun y hy => .inl hy

/-- The same for a quadratic with `a > 0` or an integer exponent. -/
theorem eventually_nhdsGT_real_quadratic {a b c p z : ℝ} (hp : (∃ k : ℤ, p = k) ∨ 0 < a) (h : a + b * z + c * z ^ 2 ≠ 0) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < a + b * y + c * y ^ 2 ∨ a + b * y + c * y ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k := by
  have hc : ContinuousAt (fun y : ℝ => a + b * y + c * y ^ 2) 0 := by fun_prop
  rcases hp with hi | ha
  swap
  · exact ((hc.eventually (lt_mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds).mono fun y hy => .inl hy
  by_cases a0 : a = 0
  · subst a0
    by_cases b0 : b = 0
    · subst b0
      have c0 : c ≠ 0 := by
        rintro rfl
        simp at h
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact .inr ⟨by simpa using ⟨c0, (Set.mem_Ioi.1 hy).ne'⟩, hi⟩
    · have hc : ContinuousAt (fun y : ℝ => b + c * y) 0 := by fun_prop
      filter_upwards [self_mem_nhdsWithin, (hc.eventually_ne (by simpa using b0)).filter_mono nhdsWithin_le_nhds] with y hy h1
      exact .inr ⟨by rw [show 0 + b * y + c * y ^ 2 = y * (b + c * y) by ring]; exact mul_ne_zero (Set.mem_Ioi.1 hy).ne' h1, hi⟩
  · exact ((hc.eventually_ne (by simpa using a0)).filter_mono nhdsWithin_le_nhds).mono fun y hy => .inr ⟨hy, hi⟩

/-- `t^n` is not zero, and it is negative only for `t < 0` and an odd integer `n`. -/
theorem rpow_pos_or_neg_of_odd {n t : ℝ} (ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k) : 0 < t ^ n ∨ t ^ n < 0 ∧ (∃ k : ℤ, n = k) ∧ ¬∃ k : ℤ, n * 2⁻¹ = k := by
  rcases ht with h | ⟨h0, k, rfl⟩
  · exact .inl (Real.rpow_pos_of_pos h n)
  rw [Real.rpow_intCast]
  rcases Int.even_or_odd k with hk | hk
  · exact .inl (hk.zpow_pos h0)
  rcases lt_or_gt_of_ne h0 with h | h
  · refine .inr ⟨hk.zpow_neg h, ⟨k, rfl⟩, fun ⟨j, hj⟩ => ?_⟩
    have : k = 2 * j := by
      have : (k : ℝ) = ((2 * j : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact (Int.not_even_iff_odd.2 hk) ⟨j, by omega⟩
  · exact .inl (zpow_pos h k)

/-- If `(a + b t^n)^p (c + d t^n)^q (e + f t^n)^r` has a value at some `t`, it has one near some `v > 0`. For an exponent that is no integer, one coefficient of its binomial must be positive. -/
theorem exists_pos_near_of_three_real_binomials {a b c d e f n p q r t : ℝ} (hp : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b) (hq : (∃ k : ℤ, q = k) ∨ 0 < c ∨ 0 < d)
    (hr : (∃ k : ℤ, r = k) ∨ 0 < e ∨ 0 < f) (ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k) (h1 : 0 < a + b * t ^ n ∨ a + b * t ^ n ≠ 0 ∧ ∃ k : ℤ, p = k)
    (h2 : 0 < c + d * t ^ n ∨ c + d * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k) (h3 : 0 < e + f * t ^ n ∨ e + f * t ^ n ≠ 0 ∧ ∃ k : ℤ, r = k) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (0 < a + b * v ^ n ∨ a + b * v ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (0 < c + d * v ^ n ∨ c + d * v ^ n ≠ 0 ∧ ∃ k : ℤ, q = k) ∧
      (0 < e + f * v ^ n ∨ e + f * v ^ n ≠ 0 ∧ ∃ k : ℤ, r = k) := by
  rcases eq_or_ne n 0 with rfl | n0
  · simp only [Real.rpow_zero] at h1 h2 h3 ⊢
    exact ⟨1, (lt_mem_nhds one_pos).mono fun v hv => ⟨hv, h1, h2, h3⟩⟩
  refine exists_pos_near_of_pos_value n0 (G := fun y => (0 < a + b * y ∨ a + b * y ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (0 < c + d * y ∨ c + d * y ≠ 0 ∧ ∃ k : ℤ, q = k) ∧
      (0 < e + f * y ∨ e + f * y ≠ 0 ∧ ∃ k : ℤ, r = k)) ?_
  have key : ∃ z : ℝ, 0 < z ∧ (0 < a + b * z ∨ a + b * z ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (0 < c + d * z ∨ c + d * z ≠ 0 ∧ ∃ k : ℤ, q = k) ∧ (0 < e + f * z ∨ e + f * z ≠ 0 ∧ ∃ k : ℤ, r = k) := by
    rcases rpow_pos_or_neg_of_odd ht with hz | ⟨hz, -⟩
    · exact ⟨_, hz, h1, h2, h3⟩
    · exact ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y from self_mem_nhdsWithin).and ((eventually_nhdsGT_real_binomial hz hp h1).and ((eventually_nhdsGT_real_binomial hz hq h2).and (eventually_nhdsGT_real_binomial hz hr h3)))).exists
  obtain ⟨z, z0, k1, k2, k3⟩ := key
  exact ⟨z, z0, (eventually_real_base (f := fun y => a + b * y) (by fun_prop) k1).and ((eventually_real_base (f := fun y => c + d * y) (by fun_prop) k2).and
    (eventually_real_base (f := fun y => e + f * y) (by fun_prop) k3))⟩

/-- If `(d + e t^n)^q (a + b t^n + c t^(2 n))^p` has a value at some `t`, it has one near some `v > 0`. For an exponent that is no integer, one coefficient of its sum must be positive.
If neither exponent is an integer and `n` is an odd integer, `a > 0`, or `c > 0` and `e ≥ 0`. -/
theorem exists_pos_near_of_real_binomial_and_quadratic {a b c d e n p q t : ℝ} (hq : (∃ k : ℤ, q = k) ∨ 0 < d ∨ 0 < e) (hp : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b ∨ 0 < c)
    (hx : (∃ k : ℤ, p = k) ∨ (∃ k : ℤ, q = k) ∨ (¬∃ k : ℤ, n = k) ∨ (∃ k : ℤ, n * 2⁻¹ = k) ∨ 0 < a ∨ 0 < c ∧ 0 ≤ e)
    (ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k) (h1 : 0 < d + e * t ^ n ∨ d + e * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k)
    (h2 : 0 < a + b * t ^ n + c * (t ^ n) ^ 2 ∨ a + b * t ^ n + c * (t ^ n) ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (0 < d + e * v ^ n ∨ d + e * v ^ n ≠ 0 ∧ ∃ k : ℤ, q = k) ∧
      (0 < a + b * v ^ n + c * (v ^ n) ^ 2 ∨ a + b * v ^ n + c * (v ^ n) ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  rcases eq_or_ne n 0 with rfl | n0
  · simp only [Real.rpow_zero] at h1 h2 ⊢
    exact ⟨1, (lt_mem_nhds one_pos).mono fun v hv => ⟨hv, h1, h2⟩⟩
  refine exists_pos_near_of_pos_value n0 (G := fun y => (0 < d + e * y ∨ d + e * y ≠ 0 ∧ ∃ k : ℤ, q = k) ∧ (0 < a + b * y + c * y ^ 2 ∨ a + b * y + c * y ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k)) ?_
  have key : ∃ z : ℝ, 0 < z ∧ (0 < d + e * z ∨ d + e * z ≠ 0 ∧ ∃ k : ℤ, q = k) ∧ (0 < a + b * z + c * z ^ 2 ∨ a + b * z + c * z ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) := by
    rcases rpow_pos_or_neg_of_odd ht with hz | ⟨hz, hn, hn2⟩
    · exact ⟨_, hz, h1, h2⟩
    have small : ((∃ k : ℤ, p = k) ∨ 0 < a) → ∃ z : ℝ, 0 < z ∧ (0 < d + e * z ∨ d + e * z ≠ 0 ∧ ∃ k : ℤ, q = k) ∧ (0 < a + b * z + c * z ^ 2 ∨ a + b * z + c * z ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) := fun h =>
      ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y from self_mem_nhdsWithin).and ((eventually_nhdsGT_real_binomial hz hq h1).and (eventually_nhdsGT_real_quadratic h (h2.elim (fun h => h.ne') fun h => h.1)))).exists
    have intq : (∃ k : ℤ, q = k) → ∃ z : ℝ, 0 < z ∧ (0 < d + e * z ∨ d + e * z ≠ 0 ∧ ∃ k : ℤ, q = k) ∧ (0 < a + b * z + c * z ^ 2 ∨ a + b * z + c * z ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) := fun hq' => by
      obtain ⟨s, hs⟩ := exists_pos_near_of_real_quadratic (n := 1) (t := t ^ n) one_ne_zero hp (by simpa only [Real.rpow_one] using h2)
      simp only [Real.rpow_one] at hs
      have h3 : ∀ᶠ y in 𝓝[≠] s, d + e * y ≠ 0 := by
        have h4 : d + e * t ^ n ≠ 0 := h1.elim (fun h => h.ne') fun h => h.1
        by_cases e0 : e = 0
        · exact .of_forall fun y => by simpa [e0] using h4
        · by_cases h5 : d + e * s = 0
          · filter_upwards [self_mem_nhdsWithin] with y hy h6
            exact hy (mul_left_cancel₀ e0 (by linarith))
          · exact ((show ContinuousAt (fun y : ℝ => d + e * y) s by fun_prop).eventually_ne h5).filter_mono nhdsWithin_le_nhds
      obtain ⟨y, h5, h6, h7⟩ := (h3.and (hs.filter_mono nhdsWithin_le_nhds)).exists
      exact ⟨y, h6, .inr ⟨h5, hq'⟩, h7⟩
    rcases hx with h | hq' | h | h | h | ⟨c0, e0⟩
    · exact small (.inl h)
    · exact intq hq'
    · exact absurd hn h
    · exact absurd h hn2
    · exact small (.inr h)
    · by_cases hi : ∃ k : ℤ, q = k
      · exact intq hi
      have d0 : 0 < d := by nlinarith [h1.resolve_right fun h => hi h.2, mul_nonneg e0 (neg_nonneg.2 hz.le)]
      refine ⟨(|a| + |b|) / c + 1, by positivity, .inl (add_pos_of_pos_of_nonneg d0 (mul_nonneg e0 (by positivity))), .inl ?_⟩
      have h1 : c * ((|a| + |b|) / c + 1) = |a| + |b| + c := by field_simp
      have h2 : 1 ≤ (|a| + |b|) / c + 1 := by linarith [show 0 ≤ (|a| + |b|) / c by positivity]
      generalize (|a| + |b|) / c + 1 = z at h1 h2 ⊢
      have h3 : c * z ^ 2 = |a| * z + |b| * z + c * z := by linear_combination z * h1
      have h4 : -(b * z) ≤ |b| * z := by nlinarith [neg_abs_le b]
      have h5 : |a| ≤ |a| * z := le_mul_of_one_le_right (abs_nonneg a) h2
      nlinarith [neg_abs_le a, mul_pos c0 (lt_of_lt_of_le one_pos h2)]
  obtain ⟨z, z0, k1, k2⟩ := key
  exact ⟨z, z0, (eventually_real_base (f := fun y => d + e * y) (by fun_prop) k1).and (eventually_real_base (f := fun y => a + b * y + c * y ^ 2) (by fun_prop) k2)⟩

end OSR.Toolkit
