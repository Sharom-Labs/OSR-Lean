module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.GDelta.MetrizableSpace
import OSR.Core.FractionalEntry
import OSR.Toolkit.PositivePointsOfProducts

/-!
# Points `x > 0` where a real power of `a x^j + b x^k` has a value

For `j ≠ k` one positive coefficient is enough, because one of the two powers wins near 0 and the other one for large `x`:

* `exists_pos_near_of_real_power_sum`: for `(a x^j + b x^k)^p`;
* `exists_pos_near_of_real_power_sum_and_binomial`: for `(a x^j + b x^k)^p (c + d x^n)^q`. If neither exponent is an integer, this needs one more condition: `(x - x^3)^(1/2) (1 - 1/x)^(1/2)` has a value only for `x < -1`.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Near a point `s > 0`, `a v^j + b v^k` is zero at most at `s`, unless it is zero for all `v > 0`. -/
theorem eventually_nhdsNE_real_power_sum_ne {a b j k s : ℝ} (hs : 0 < s) (h : ∃ v : ℝ, 0 < v ∧ a * v ^ j + b * v ^ k ≠ 0) : ∀ᶠ v in 𝓝[≠] s, a * v ^ j + b * v ^ k ≠ 0 := by
  have hc : ContinuousAt (fun v : ℝ => a * v ^ j + b * v ^ k) s := by
    have h1 := Real.continuousAt_rpow_const s j (.inl hs.ne')
    have h2 := Real.continuousAt_rpow_const s k (.inl hs.ne')
    fun_prop
  by_cases h0 : a * s ^ j + b * s ^ k = 0
  swap
  · exact (hc.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, h1⟩ := h
  have pos : ∀ {v : ℝ}, 0 < v → ∀ r : ℝ, 0 < v ^ r := fun hv r => Real.rpow_pos_of_pos hv r
  have hsplit : ∀ {v : ℝ}, 0 < v → a * v ^ j + b * v ^ k = v ^ k * (a * v ^ (j - k) + b) := fun {v} hv => by
    rw [show v ^ j = v ^ k * v ^ (j - k) by rw [← Real.rpow_add hv]; congr 1; ring]; ring
  have g0 : a * s ^ (j - k) + b = 0 := by
    have := hsplit hs ▸ h0
    exact (mul_eq_zero.1 this).resolve_left (pos hs k).ne'
  have g1 : a * u ^ (j - k) + b ≠ 0 := fun h => h1 (by rw [hsplit hu, h, mul_zero])
  have a0 : a ≠ 0 := by
    rintro rfl
    exact g1 (by linarith)
  have jk : j - k ≠ 0 := by
    intro h
    rw [h, Real.rpow_zero] at g0 g1
    exact g1 g0
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds hs)] with v hv hv0 h2
  have g2 : a * v ^ (j - k) + b = 0 := (mul_eq_zero.1 (hsplit hv0 ▸ h2)).resolve_left (pos hv0 k).ne'
  have e : v ^ (j - k) = s ^ (j - k) := mul_left_cancel₀ a0 (by linarith)
  exact hv ((Real.rpow_left_injOn jk) hv0.le hs.le e)

/-- `a v^j + b v^k` is positive for some `v > 0` if `j ≠ k` and one coefficient is positive. -/
theorem exists_pos_real_power_sum {a b j k : ℝ} (hjk : j ≠ k) (h : 0 < a ∨ 0 < b) : ∃ v : ℝ, 0 < v ∧ 0 < a * v ^ j + b * v ^ k := by
  have key : ∀ {a b j k : ℝ}, j ≠ k → 0 < a → ∃ v : ℝ, 0 < v ∧ 0 < a * v ^ j + b * v ^ k := fun {a b j k} hjk ha => by
    have hjk' : j - k ≠ 0 := sub_ne_zero.2 hjk
    refine ⟨((|b| + 1) / a) ^ (j - k)⁻¹, by positivity, ?_⟩
    have hz : 0 < (|b| + 1) / a := by positivity
    have hv : 0 < ((|b| + 1) / a) ^ (j - k)⁻¹ := by positivity
    have e : (((|b| + 1) / a) ^ (j - k)⁻¹) ^ (j - k) = (|b| + 1) / a := Real.rpow_inv_rpow hz.le hjk'
    generalize ((|b| + 1) / a) ^ (j - k)⁻¹ = v at hv e ⊢
    rw [show v ^ j = v ^ k * v ^ (j - k) by rw [← Real.rpow_add hv]; congr 1; ring, e, show a * (v ^ k * ((|b| + 1) / a)) + b * v ^ k = v ^ k * (|b| + 1 + b) by field_simp]
    exact mul_pos (Real.rpow_pos_of_pos hv k) (by linarith [neg_abs_le b])
  rcases h with h | h
  · exact key hjk h
  · obtain ⟨v, h1, h2⟩ := key (a := b) (b := a) hjk.symm h
    exact ⟨v, h1, by linarith⟩

/-- If `(a t^j + b t^k)^p` has a value at some `t`, it has one near some `v > 0`. For a `p` that is no integer, `a` or `b` must be positive. -/
theorem exists_pos_near_of_real_power_sum {a b j k p t : ℝ} (hjk : j ≠ k) (hp : (∃ i : ℤ, p = i) ∨ 0 < a ∨ 0 < b) (h : 0 < a * t ^ j + b * t ^ k ∨ a * t ^ j + b * t ^ k ≠ 0 ∧ ∃ i : ℤ, p = i) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (0 < a * v ^ j + b * v ^ k ∨ a * v ^ j + b * v ^ k ≠ 0 ∧ ∃ i : ℤ, p = i) := by
  have hc : ∀ {s : ℝ}, 0 < s → ContinuousAt (fun v : ℝ => a * v ^ j + b * v ^ k) s := fun {s} hs => by
    have h1 := Real.continuousAt_rpow_const s j (.inl hs.ne')
    have h2 := Real.continuousAt_rpow_const s k (.inl hs.ne')
    fun_prop
  have hab : 0 < a ∨ 0 < b ∨ a < 0 ∨ b < 0 := by
    by_contra hh
    push Not at hh
    have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    simp [ha, hb] at h
  by_cases h1 : 0 < a ∨ 0 < b
  · obtain ⟨s, s0, hs⟩ := exists_pos_real_power_sum hjk h1
    exact ⟨s, (lt_mem_nhds s0).and (((hc s0).eventually (lt_mem_nhds hs)).mono fun v hv => .inl hv)⟩
  · have hi := hp.resolve_right h1
    obtain ⟨s, s0, hs⟩ := exists_pos_real_power_sum (a := -a) (b := -b) hjk (by rcases hab with h | h | h | h <;> [exact absurd (.inl h) h1; exact absurd (.inr h) h1; exact .inl (by linarith); exact .inr (by linarith)])
    exact ⟨s, (lt_mem_nhds s0).and (((hc s0).eventually_ne (by linarith)).mono fun v hv => .inr ⟨hv, hi⟩)⟩

/-- If `(a t^j + b t^k)^p (c + d t^n)^q` has a value at some `t`, it has one near some `v > 0`. For an exponent that is no integer, one coefficient of its sum must be positive.
If neither exponent is an integer, one of the sums must have no negative coefficient, or `t > 0`. -/
theorem exists_pos_near_of_real_power_sum_and_binomial {a b c d j k n p q t : ℝ} (hjk : j ≠ k) (hp : (∃ i : ℤ, p = i) ∨ 0 < a ∨ 0 < b) (hq : (∃ i : ℤ, q = i) ∨ 0 < c ∨ 0 < d)
    (hx : (∃ i : ℤ, p = i) ∨ (∃ i : ℤ, q = i) ∨ 0 < t ∨ 0 ≤ a ∧ 0 ≤ b ∨ 0 ≤ c ∧ 0 ≤ d) (ht : 0 < t ∨ t ≠ 0 ∧ ∃ i : ℤ, n = i)
    (h1 : 0 < a * t ^ j + b * t ^ k ∨ a * t ^ j + b * t ^ k ≠ 0 ∧ ∃ i : ℤ, p = i) (h2 : 0 < c + d * t ^ n ∨ c + d * t ^ n ≠ 0 ∧ ∃ i : ℤ, q = i) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (0 < a * v ^ j + b * v ^ k ∨ a * v ^ j + b * v ^ k ≠ 0 ∧ ∃ i : ℤ, p = i) ∧ (0 < c + d * v ^ n ∨ c + d * v ^ n ≠ 0 ∧ ∃ i : ℤ, q = i) := by
  have hc1 : ∀ {s : ℝ}, 0 < s → ContinuousAt (fun v : ℝ => a * v ^ j + b * v ^ k) s := fun {s} hs => by
    have h1 := Real.continuousAt_rpow_const s j (.inl hs.ne')
    have h2 := Real.continuousAt_rpow_const s k (.inl hs.ne')
    fun_prop
  have hc2 : ∀ {s : ℝ}, 0 < s → ContinuousAt (fun v : ℝ => c + d * v ^ n) s := fun {s} hs => by
    have h1 := Real.continuousAt_rpow_const s n (.inl hs.ne')
    fun_prop
  -- one point is enough
  suffices key : ∃ s : ℝ, 0 < s ∧ (0 < a * s ^ j + b * s ^ k ∨ a * s ^ j + b * s ^ k ≠ 0 ∧ ∃ i : ℤ, p = i) ∧ (0 < c + d * s ^ n ∨ c + d * s ^ n ≠ 0 ∧ ∃ i : ℤ, q = i) by
    obtain ⟨s, s0, k1, k2⟩ := key
    exact ⟨s, (lt_mem_nhds s0).and ((eventually_real_base (hc1 s0) k1).and (eventually_real_base (hc2 s0) k2))⟩
  obtain ⟨s1, hs1⟩ := exists_pos_near_of_real_power_sum hjk hp h1
  obtain ⟨s2, hs2⟩ := exists_pos_near_of_three_real_binomials (e := 1) (f := 0) (r := 0) (a := c) (b := d) (c := 1) (d := 0) (q := 0) hq (.inr (.inl one_pos)) (.inr (.inl one_pos)) ht h2 (.inl (by simp)) (.inl (by simp))
  have p1 := hs1.self_of_nhds
  have p2 := hs2.self_of_nhds
  rcases hx with hi | hi | ht | ⟨a0, b0⟩ | ⟨c0, d0⟩
  · have g := eventually_nhdsNE_real_power_sum_ne (a := a) (b := b) (j := j) (k := k) p2.1 ⟨s1, p1.1, p1.2.elim (fun h => h.ne') fun h => h.1⟩
    obtain ⟨v, k1, k2⟩ := (g.and (hs2.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨v, k2.1, .inr ⟨k1, hi⟩, k2.2.1⟩
  · have g := eventually_nhdsNE_real_power_sum_ne (a := d) (b := c) (j := n) (k := 0) p1.1 ⟨s2, p2.1, by
      have := p2.2.1.elim (fun h => h.ne') fun h => h.1
      simpa [add_comm] using this⟩
    obtain ⟨v, k1, k2⟩ := (g.and (hs1.filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨v, k2.1, k2.2, .inr ⟨by simpa [add_comm] using k1, hi⟩⟩
  · exact ⟨t, ht, h1, h2⟩
  · refine ⟨s2, p2.1, ?_, p2.2.1⟩
    have e1 : 0 < s2 ^ j := Real.rpow_pos_of_pos p2.1 _
    have e2 : 0 < s2 ^ k := Real.rpow_pos_of_pos p2.1 _
    rcases a0.lt_or_eq with h | h
    · exact .inl (add_pos_of_pos_of_nonneg (mul_pos h e1) (mul_nonneg b0 e2.le))
    rcases b0.lt_or_eq with h' | h'
    · exact .inl (add_pos_of_nonneg_of_pos (mul_nonneg a0 e1.le) (mul_pos h' e2))
    · rw [← h, ← h'] at h1
      simp at h1
  · refine ⟨s1, p1.1, p1.2, ?_⟩
    have e2 : 0 < s1 ^ n := Real.rpow_pos_of_pos p1.1 _
    rcases c0.lt_or_eq with h | h
    · exact .inl (add_pos_of_pos_of_nonneg h (mul_nonneg d0 e2.le))
    rcases d0.lt_or_eq with h' | h'
    · exact .inl (add_pos_of_nonneg_of_pos c0 (mul_pos h' e2))
    · rw [← h, ← h'] at h2
      simp at h2

/-- The last condition of `exists_pos_near_of_real_power_sum_and_binomial` from the four conditions in which a rule states it. -/
theorem nonneg_sum_of_real_conditions {a b c d j k n p q t : ℝ} (hj : 0 < t ∨ t ≠ 0 ∧ ∃ i : ℤ, j = i) (hk : 0 < t ∨ t ≠ 0 ∧ ∃ i : ℤ, k = i) (hn : 0 < t ∨ t ≠ 0 ∧ ∃ i : ℤ, n = i)
    (h1 : (∃ i : ℤ, p = i) ∨ (∃ i : ℤ, q = i) ∨ (¬∃ i : ℤ, j = i) ∨ (¬∃ i : ℤ, k = i) ∨ (¬∃ i : ℤ, n = i) ∨ (0 < a ∨ a = 0) ∨ 0 < c ∨ c = 0)
    (h2 : (∃ i : ℤ, p = i) ∨ (∃ i : ℤ, q = i) ∨ (¬∃ i : ℤ, j = i) ∨ (¬∃ i : ℤ, k = i) ∨ (¬∃ i : ℤ, n = i) ∨ (0 < a ∨ a = 0) ∨ 0 < d ∨ d = 0)
    (h3 : (∃ i : ℤ, p = i) ∨ (∃ i : ℤ, q = i) ∨ (¬∃ i : ℤ, j = i) ∨ (¬∃ i : ℤ, k = i) ∨ (¬∃ i : ℤ, n = i) ∨ (0 < b ∨ b = 0) ∨ 0 < c ∨ c = 0)
    (h4 : (∃ i : ℤ, p = i) ∨ (∃ i : ℤ, q = i) ∨ (¬∃ i : ℤ, j = i) ∨ (¬∃ i : ℤ, k = i) ∨ (¬∃ i : ℤ, n = i) ∨ (0 < b ∨ b = 0) ∨ 0 < d ∨ d = 0) :
    (∃ i : ℤ, p = i) ∨ (∃ i : ℤ, q = i) ∨ 0 < t ∨ 0 ≤ a ∧ 0 ≤ b ∨ 0 ≤ c ∧ 0 ≤ d := by
  by_cases i1 : ∃ i : ℤ, p = i
  · exact .inl i1
  by_cases i2 : ∃ i : ℤ, q = i
  · exact .inr (.inl i2)
  by_cases t0 : 0 < t
  · exact .inr (.inr (.inl t0))
  have g : ∀ {u w : ℝ}, ((∃ i : ℤ, p = i) ∨ (∃ i : ℤ, q = i) ∨ (¬∃ i : ℤ, j = i) ∨ (¬∃ i : ℤ, k = i) ∨ (¬∃ i : ℤ, n = i) ∨ (0 < u ∨ u = 0) ∨ 0 < w ∨ w = 0) → 0 ≤ u ∨ 0 ≤ w := by
    intro u w h
    rcases h with h | h | h | h | h | h | h
    · exact absurd h i1
    · exact absurd h i2
    · exact absurd (hj.resolve_left t0).2 h
    · exact absurd (hk.resolve_left t0).2 h
    · exact absurd (hn.resolve_left t0).2 h
    · exact .inl (h.elim le_of_lt fun h => h.ge)
    · exact .inr (h.elim le_of_lt fun h => h.ge)
  refine .inr (.inr (.inr ?_))
  by_cases a0 : 0 ≤ a
  · by_cases b0 : 0 ≤ b
    · exact .inl ⟨a0, b0⟩
    · exact .inr ⟨(g h3).resolve_left b0, (g h4).resolve_left b0⟩
  · exact .inr ⟨(g h1).resolve_left a0, (g h2).resolve_left a0⟩

end OSR.Toolkit
