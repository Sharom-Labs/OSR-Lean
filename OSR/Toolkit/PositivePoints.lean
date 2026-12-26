module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OSR.Toolkit.PowersOfXOutOfSums

/-!
# Points `x > 0` where sums of real powers have a value

A real rule with the cut `x > 0` has to leave a point where the integrand has a value. If the integrand has a value anywhere, it has one near a point `x > 0`:

* `exists_pos_near_of_two_real_binomials`: for `(c + d x^n)^q (e + f x^n)^r`;
* `exists_pos_near_of_real_quadratic`: for `(a + b x^n + c x^(2 n))^p`;
* `exists_pos_near_of_real_binomial_of_double_exponent`: for `(a + c x^(2 n))^p`;
* `exists_pos_of_binomial_and_reciprocal_binomial`: for `(a + b z)^p (c + d/z)^q` with `z = x^n`.

For an exponent that is no integer, some of the coefficients must be positive.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A binomial that has a value for an integer exponent, or has a positive coefficient, has one after a change of sign. -/
theorem exists_flip_of_real_binomial {c d q z : ℝ} (hq : (∃ k : ℤ, q = k) ∨ 0 < c ∨ 0 < d) (h : 0 < c + d * z ∨ c + d * z ≠ 0 ∧ ∃ k : ℤ, q = k) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1 ∧ ∃ k : ℤ, q = k) ∧ (0 < σ * c ∨ 0 < σ * d) ∧ (0 < σ * c + σ * d * z ∨ σ * c + σ * d * z ≠ 0 ∧ ∃ k : ℤ, q = k) := by
  by_cases h1 : 0 < c ∨ 0 < d
  · exact ⟨1, .inl rfl, by simpa using h1, by simpa using h⟩
  have hq := hq.resolve_right h1
  push Not at h1
  have h0 : c + d * z ≠ 0 := h.elim (fun h => h.ne') fun h => h.1
  refine ⟨-1, .inr ⟨rfl, hq⟩, ?_, .inr ⟨fun h2 => h0 (by linarith), hq⟩⟩
  by_contra h2
  push Not at h2
  have e1 : c = 0 := by linarith [h1.1, h2.1]
  have e2 : d = 0 := by linarith [h1.2, h2.2]
  exact h0 (by rw [e1, e2]; ring)

/-- Two binomials in `x^n` that have a value at some `t` have one near a point `s > 0`. -/
theorem exists_pos_near_of_two_real_binomials {c d e f n q r t : ℝ} (hq : (∃ k : ℤ, q = k) ∨ 0 < c ∨ 0 < d) (hr : (∃ k : ℤ, r = k) ∨ 0 < e ∨ 0 < f)
    (ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k) (h1 : 0 < c + d * t ^ n ∨ c + d * t ^ n ≠ 0 ∧ ∃ k : ℤ, q = k) (h2 : 0 < e + f * t ^ n ∨ e + f * t ^ n ≠ 0 ∧ ∃ k : ℤ, r = k) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (0 < c + d * v ^ n ∨ c + d * v ^ n ≠ 0 ∧ ∃ k : ℤ, q = k) ∧ (0 < e + f * v ^ n ∨ e + f * v ^ n ≠ 0 ∧ ∃ k : ℤ, r = k) := by
  obtain ⟨σ, hσ, k1, k2⟩ := exists_flip_of_real_binomial hq h1
  obtain ⟨τ, hτ, k3, k4⟩ := exists_flip_of_real_binomial hr h2
  obtain ⟨s, hs, l1, l2⟩ := exists_pos_of_two_real_binomials k1 k3 ht k2 k4
  have back : ∀ {σ c d q z : ℝ}, (σ = 1 ∨ σ = -1 ∧ ∃ k : ℤ, q = k) → (0 < σ * c + σ * d * z ∨ σ * c + σ * d * z ≠ 0 ∧ ∃ k : ℤ, q = k) → (0 < c + d * z ∨ c + d * z ≠ 0 ∧ ∃ k : ℤ, q = k) := fun {σ c d q z} hσ h => by
    rcases hσ with rfl | ⟨rfl, hq⟩
    · simpa using h
    · refine .inr ⟨fun h0 => ?_, hq⟩
      have h3 := h.elim (fun h => h.ne') fun h => h.1
      exact h3 (by linear_combination (-1 : ℝ) * h0)
  have near : ∀ {c d q : ℝ}, (0 < c + d * s ^ n ∨ c + d * s ^ n ≠ 0 ∧ ∃ k : ℤ, q = k) → ∀ᶠ v in 𝓝 s, 0 < c + d * v ^ n ∨ c + d * v ^ n ≠ 0 ∧ ∃ k : ℤ, q = k := fun {c d q} h => by
    have hc : ContinuousAt (fun v : ℝ => c + d * v ^ n) s := by
      have := Real.continuousAt_rpow_const s n (.inl hs.ne')
      fun_prop
    rcases h with h | ⟨h, hq⟩
    · exact (hc.eventually (lt_mem_nhds h)).mono fun v hv => .inl hv
    · exact (hc.eventually_ne h).mono fun v hv => .inr ⟨hv, hq⟩
  exact ⟨s, (lt_mem_nhds hs).and ((near (back hσ l1)).and (near (back hτ l2)))⟩

/-- A quadratic in `x^n` that has a value at some `t` has one near a point `s > 0`, if its exponent is an integer or one of its coefficients is positive. -/
theorem exists_pos_near_of_real_quadratic {a b c n p t : ℝ} (n0 : n ≠ 0) (hp : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b ∨ 0 < c)
    (h : 0 < a + b * t ^ n + c * (t ^ n) ^ 2 ∨ a + b * t ^ n + c * (t ^ n) ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (0 < a + b * v ^ n + c * (v ^ n) ^ 2 ∨ a + b * v ^ n + c * (v ^ n) ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  have hz : ∃ z : ℝ, 0 < z ∧ (0 < a + b * z + c * z ^ 2 ∨ a + b * z + c * z ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) := by
    by_cases hi : ∃ k : ℤ, p = k
    · by_contra hz
      push Not at hz
      have key : ∀ z : ℝ, 0 < z → a + b * z + c * z ^ 2 = 0 := fun z h0 => by
        by_contra h1
        obtain ⟨k, hk⟩ := hi
        exact (hz z h0).2 h1 k hk
      have e1 := key 1 one_pos
      have e2 := key 2 two_pos
      have e3 := key 3 three_pos
      have ec : c = 0 := by linarith
      have eb : b = 0 := by linarith
      have ea : a = 0 := by linarith
      have h1 : a + b * t ^ n + c * (t ^ n) ^ 2 ≠ 0 := h.elim (fun h => h.ne') fun h => h.1
      exact h1 (by rw [ea, eb, ec]; ring)
    have h := h.resolve_right fun h => hi h.2
    rcases hp.resolve_left hi with ha | hb | hc
    · have hc : ContinuousAt (fun z : ℝ => a + b * z + c * z ^ 2) 0 := by fun_prop
      have h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < a + b * z + c * z ^ 2 := (hc.eventually (lt_mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
      obtain ⟨z, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
      exact ⟨z, h3, .inl h2⟩
    · rcases le_or_gt (t ^ n) 0 with h0 | h0
      swap
      · exact ⟨_, h0, .inl h⟩
      by_cases ha : 0 < a
      · have hc : ContinuousAt (fun z : ℝ => a + b * z + c * z ^ 2) 0 := by fun_prop
        have h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < a + b * z + c * z ^ 2 := (hc.eventually (lt_mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
        obtain ⟨z, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨z, h3, .inl h2⟩
      · refine ⟨-t ^ n, ?_, .inl ?_⟩
        · rcases h0.lt_or_eq with h1 | h1
          · linarith
          · rw [h1] at h; exact absurd (by simpa using h) ha
        · nlinarith [mul_nonneg hb.le (neg_nonneg.2 h0)]
    · refine ⟨(|a| + |b|) / c + 1, by positivity, .inl ?_⟩
      have h1 : c * ((|a| + |b|) / c + 1) = |a| + |b| + c := by field_simp
      have h2 : 1 ≤ (|a| + |b|) / c + 1 := by linarith [show 0 ≤ (|a| + |b|) / c by positivity]
      generalize (|a| + |b|) / c + 1 = z at h1 h2 ⊢
      have h3 : c * z ^ 2 = |a| * z + |b| * z + c * z := by linear_combination z * h1
      have h4 : -(b * z) ≤ |b| * z := by nlinarith [neg_abs_le b]
      have h5 : |a| ≤ |a| * z := le_mul_of_one_le_right (abs_nonneg a) h2
      nlinarith [neg_abs_le a, mul_pos hc (lt_of_lt_of_le one_pos h2)]
  obtain ⟨z, z0, hz⟩ := hz
  have hs : 0 < z ^ n⁻¹ := Real.rpow_pos_of_pos z0 _
  have e : (z ^ n⁻¹) ^ n = z := Real.rpow_inv_rpow z0.le n0
  have hc : ContinuousAt (fun v : ℝ => a + b * v ^ n + c * (v ^ n) ^ 2) (z ^ n⁻¹) := by
    have := Real.continuousAt_rpow_const (z ^ n⁻¹) n (.inl hs.ne')
    fun_prop
  refine ⟨z ^ n⁻¹, (lt_mem_nhds hs).and ?_⟩
  rcases hz with h | ⟨h, hp⟩
  · exact (hc.eventually (lt_mem_nhds (by simpa only [e] using h))).mono fun v hv => .inl hv
  · exact (hc.eventually_ne (by simpa only [e] using h)).mono fun v hv => .inr ⟨hv, hp⟩

/-- A binomial in `x^(2 n)` that has a value at some `t` where `x^n` has one has a value near `|t|`. -/
theorem exists_pos_near_of_real_binomial_of_double_exponent {a c n p t : ℝ} (ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, n = k)
    (h : 0 < a + c * (t ^ n) ^ 2 ∨ a + c * (t ^ n) ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (0 < a + c * (v ^ n) ^ 2 ∨ a + c * (v ^ n) ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  have t0 : 0 < |t| := abs_pos.2 (ht.elim (fun h => h.ne') fun h => h.1)
  have e : (|t| ^ n) ^ 2 = (t ^ n) ^ 2 := by
    rcases ht with ht | ⟨-, k, rfl⟩
    · rw [abs_of_pos ht]
    · rw [Real.rpow_intCast, Real.rpow_intCast, ← abs_zpow, sq_abs]
  have hc : ContinuousAt (fun v : ℝ => a + c * (v ^ n) ^ 2) |t| := by
    have := Real.continuousAt_rpow_const |t| n (.inl t0.ne')
    fun_prop
  refine ⟨|t|, (lt_mem_nhds t0).and ?_⟩
  rcases h with h | ⟨h, hp⟩
  · exact (hc.eventually (lt_mem_nhds (by simpa only [e] using h))).mono fun v hv => .inl hv
  · exact (hc.eventually_ne (by simpa only [e] using h)).mono fun v hv => .inr ⟨hv, hp⟩

/-- `u + v z > 0` for all large `z` if `v > 0`. -/
theorem eventually_atTop_linear_pos {u v : ℝ} (hv : 0 < v) : ∀ᶠ z : ℝ in atTop, 0 < u + v * z := by
  filter_upwards [eventually_gt_atTop (-u / v)] with z hz
  have := (div_lt_iff₀ hv).1 hz
  linarith

/-- `u + v z ≠ 0` for all large `z` if `u` and `v` are not both `0`. -/
theorem eventually_atTop_linear_ne {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) : ∀ᶠ z : ℝ in atTop, u + v * z ≠ 0 := by
  by_cases hv : v = 0
  · subst hv
    exact .of_forall fun z => by simpa using h
  · filter_upwards [eventually_gt_atTop (-u / v)] with z hz h0
    refine hz.ne' ?_
    field_simp
    linarith

/-- `u + v z > 0` for all small `z > 0` if `u > 0`. -/
theorem eventually_nhdsGT_linear_pos {u v : ℝ} (hu : 0 < u) : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < u + v * z := by
  have hc : ContinuousAt (fun z : ℝ => u + v * z) 0 := by fun_prop
  exact (hc.eventually (lt_mem_nhds (by simpa using hu))).filter_mono nhdsWithin_le_nhds

/-- `u + v z ≠ 0` for all small `z > 0` if `u` and `v` are not both `0`. -/
theorem eventually_nhdsGT_linear_ne {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) : ∀ᶠ z in 𝓝[>] (0 : ℝ), u + v * z ≠ 0 := by
  by_cases hu : u = 0
  · subst hu
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using ⟨by simpa using h, ne_of_gt hz⟩
  · have hc : ContinuousAt (fun z : ℝ => u + v * z) 0 := by fun_prop
    exact (hc.eventually_ne (by simpa using hu)).filter_mono nhdsWithin_le_nhds

/-- `a + b z` and `c + d/z` that have a value for the exponents `p` and `q` at some `w ≠ 0` have one at some `z > 0`. Without the last condition the only such points can be negative, as for `(1 - z)^(1/2) (1 - 1/z)^(1/2)`. -/
theorem exists_pos_of_binomial_and_reciprocal_binomial {a b c d p q w : ℝ} (hw : w ≠ 0) (hab : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b) (hcd : 0 < c ∨ 0 < d)
    (hbd : (∃ k : ℤ, p = k) ∨ 0 ≤ b ∨ 0 ≤ d ∨ b * d < a * c) (h1 : 0 < a + b * w ∨ a + b * w ≠ 0 ∧ ∃ k : ℤ, p = k)
    (h2 : 0 < c + d * w⁻¹ ∨ c + d * w⁻¹ ≠ 0 ∧ ∃ k : ℤ, q = k) :
    ∃ z : ℝ, 0 < z ∧ (0 < a + b * z ∨ a + b * z ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (0 < c + d * z⁻¹ ∨ c + d * z⁻¹ ≠ 0 ∧ ∃ k : ℤ, q = k) := by
  rcases lt_or_gt_of_ne hw with hw | hw
  swap
  · exact ⟨w, hw, h1, h2⟩
  have back : ∀ {z : ℝ}, 0 < z → 0 < d + c * z → 0 < c + d * z⁻¹ := fun {z} hz h => by
    have e : c + d * z⁻¹ = (d + c * z) * z⁻¹ := by field_simp; ring
    rw [e]; exact mul_pos h (inv_pos.2 hz)
  have hC : ∀ {l : Filter ℝ}, (∀ᶠ z in l, 0 < z) → (∀ᶠ z in l, 0 < d + c * z) → ∀ᶠ z in l, 0 < z ∧ (0 < c + d * z⁻¹ ∨ c + d * z⁻¹ ≠ 0 ∧ ∃ k : ℤ, q = k) :=
    fun h3 h4 => (h3.and h4).mono fun z h => ⟨h.1, .inl (back h.1 h.2)⟩
  have small : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
  have large : ∀ᶠ z : ℝ in atTop, 0 < z := eventually_gt_atTop 0
  by_cases hp : ∃ k : ℤ, p = k
  · have h0 : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      exact h1.elim (fun h => by simp [h0] at h) fun h => h.1 (by simp [h0])
    rcases hcd with h | h
    · obtain ⟨z, h3, h4⟩ := ((hC large (eventually_atTop_linear_pos h)).and (eventually_atTop_linear_ne h0)).exists
      exact ⟨z, h3.1, .inr ⟨h4, hp⟩, h3.2⟩
    · obtain ⟨z, h3, h4⟩ := ((hC small (eventually_nhdsGT_linear_pos h)).and (eventually_nhdsGT_linear_ne h0)).exists
      exact ⟨z, h3.1, .inr ⟨h4, hp⟩, h3.2⟩
  have h1 := h1.resolve_right fun h => hp h.2
  have hab := hab.resolve_left hp
  have hbd := hbd.resolve_left hp
  have ha : 0 < a := by
    rcases hab with h | h
    · exact h
    · nlinarith
  by_cases hq : ∃ k : ℤ, q = k
  · have h0 : d ≠ 0 ∨ c ≠ 0 := hcd.symm.imp ne_of_gt ne_of_gt
    obtain ⟨z, ⟨h3, h4⟩, h5⟩ := ((small.and (eventually_nhdsGT_linear_pos (v := b) ha)).and (eventually_nhdsGT_linear_ne h0)).exists
    refine ⟨z, h3, .inl h4, .inr ⟨fun h6 => h5 ?_, hq⟩⟩
    have h7 : (c + d * z⁻¹) * z = 0 := by rw [h6, zero_mul]
    rw [add_mul, mul_assoc, inv_mul_cancel₀ h3.ne', mul_one] at h7
    linarith
  have h2 := h2.resolve_right fun h => hq h.2
  have hc : 0 < c := by
    rcases hcd with h | h
    · exact h
    · have := mul_neg_of_pos_of_neg h (inv_lt_zero.2 hw)
      linarith
  rcases le_or_gt 0 b with hb | hb
  · obtain ⟨z, h3⟩ := (hC large (eventually_atTop_linear_pos hc)).exists
    exact ⟨z, h3.1, .inl (by have := mul_nonneg hb h3.1.le; linarith), h3.2⟩
  rcases le_or_gt 0 d with hd | hd
  · obtain ⟨z, h3, h4⟩ := (small.and (eventually_nhdsGT_linear_pos (v := b) ha)).exists
    exact ⟨z, h3, .inl h4, .inl (by have := mul_nonneg hd (inv_pos.2 h3).le; linarith)⟩
  have h3 := (hbd.resolve_left (not_le.2 hb)).resolve_left (not_le.2 hd)
  obtain ⟨z, h4, h5⟩ := exists_between (show -d / c < a / -b by rw [div_lt_div_iff₀ hc (neg_pos.2 hb)]; nlinarith)
  have hz : 0 < z := (div_pos (neg_pos.2 hd) hc).trans h4
  rw [div_lt_iff₀ hc] at h4
  rw [lt_div_iff₀ (neg_pos.2 hb)] at h5
  exact ⟨z, hz, .inl (by linarith), .inl (back hz (by linarith))⟩

end OSR.Toolkit
