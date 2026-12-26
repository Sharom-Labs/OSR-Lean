module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import OSR.Core.FractionalEntry
import OSR.Toolkit.PositivePointsOfFunctions
import OSR.Toolkit.PositivePointsOfPowerSums
import OSR.Toolkit.PositivePointsOfProducts

/-!
# Points `x > 0` where a power of `a + b F(c x^n)` has a value, for a logarithm or an inverse function `F`

* `exists_pos_near_of_arctan`, `exists_pos_near_of_arccot`, `exists_pos_near_of_artanh`, `exists_pos_near_of_arcoth`: for `(a + b F(c x^n))^p`;
* `exists_pos_log`, `exists_pos_log_of_power`: a positive `y` for `(a + b log(c y))^p` and `(a + b log(c (d + e y)^p))^q`;
* `exists_pos_near_with_real_binomial`: the same for `x`, with a second factor `(f + g x^s)^r`.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `(a + b arctan(c y))^p` has a value for some `y > 0` if it has one anywhere and `p` is an integer, or `a ≥ 0` and one of `a`, `b c` is positive. -/
theorem exists_pos_arctan {a b c p y : ℝ} (hp : (∃ k : ℤ, p = k) ∨ 0 ≤ a) (hq : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b * c)
    (h : 0 < a + b * Real.arctan (c * y) ∨ a + b * Real.arctan (c * y) ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ z : ℝ, 0 < z ∧ (0 < a + b * Real.arctan (c * z) ∨ a + b * Real.arctan (c * z) ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  have hy0 : a + b * Real.arctan (c * y) ≠ 0 := h.elim (fun h => h.ne') fun h => h.1
  by_cases hk : ∃ k : ℤ, p = k
  · by_cases h6 : a + b * Real.arctan (c * 1) = 0
    · refine ⟨2, two_pos, .inr ⟨fun h7 => ?_, hk⟩⟩
      have b0 : b ≠ 0 := fun b0 => by simp only [b0, zero_mul, add_zero] at h6 hy0; exact hy0 h6
      have h8 := Real.arctan_injective (mul_left_cancel₀ b0 (show b * Real.arctan (c * 1) = b * Real.arctan (c * 2) by linarith))
      have c0 : c = 0 := by linarith
      simp only [c0, zero_mul, Real.arctan_zero, mul_zero, add_zero] at h6 hy0
      exact hy0 h6
    · exact ⟨1, one_pos, .inr ⟨h6, hk⟩⟩
  · have ha := hp.resolve_left hk
    rcases hq.resolve_left hk with h1 | h1
    · have h2 : ContinuousAt (fun z : ℝ => a + b * Real.arctan (c * z)) 0 := by fun_prop
      have h3 := h2.eventually (lt_mem_nhds (show 0 < a + b * Real.arctan (c * 0) by simpa using h1))
      obtain ⟨z, h4, h5⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Set.Ioi 0)).exists
      exact ⟨z, h5, .inl h4⟩
    · refine ⟨1, one_pos, .inl (add_pos_of_nonneg_of_pos ha ?_)⟩
      rw [mul_one]
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · exact mul_pos hb (Real.arctan_pos.2 hc)
      · exact mul_pos_of_neg_of_neg hb (Real.arctan_lt_zero.2 hc)

theorem continuousAt_real_artanh {u : ℝ} (h : -1 < u ∧ u < 1) : ContinuousAt Real.artanh u := by
  have h1 : 1 - u ≠ 0 := by linarith [h.2]
  have h2 : √((1 + u) / (1 - u)) ≠ 0 := (Real.sqrt_pos.2 (div_pos (by linarith [h.1]) (by linarith [h.2]))).ne'
  unfold Real.artanh
  exact ((ContinuousAt.div (by fun_prop) (by fun_prop) h1).sqrt).log h2

/-- The same for `artanh`, which has values from -1 to 1 only: here `a > 0` or `b c > 0` is enough. -/
theorem exists_pos_artanh {a b c p y : ℝ} (hq : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b * c)
    (h : (-1 < c * y ∧ c * y < 1) ∧ (0 < a + b * Real.artanh (c * y) ∨ a + b * Real.artanh (c * y) ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    ∃ z : ℝ, 0 < z ∧ (-1 < c * z ∧ c * z < 1) ∧ (0 < a + b * Real.artanh (c * z) ∨ a + b * Real.artanh (c * z) ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  have hy0 : a + b * Real.artanh (c * y) ≠ 0 := h.2.elim (fun h => h.ne') fun h => h.1
  by_cases c0 : c = 0
  · subst c0
    exact ⟨1, one_pos, by simpa only [zero_mul] using h⟩
  have hc := abs_pos.2 c0
  have key : ∀ r : ℝ, 0 < r → r < 1 → (-1 < c * (r / |c|) ∧ c * (r / |c|) < 1) ∧ (c * (r / |c|) = r ∧ 0 < c ∨ c * (r / |c|) = -r ∧ c < 0) := fun r h0 h1 => by
    rcases lt_or_gt_of_ne c0 with h | h
    · have e : c * (r / |c|) = -r := by rw [abs_of_neg h]; field_simp
      rw [e]; exact ⟨⟨by linarith, by linarith⟩, .inr ⟨rfl, h⟩⟩
    · have e : c * (r / |c|) = r := by rw [abs_of_pos h]; field_simp
      rw [e]; exact ⟨⟨by linarith, by linarith⟩, .inl ⟨rfl, h⟩⟩
  by_cases hk : ∃ k : ℤ, p = k
  · obtain ⟨k1, k2⟩ := key (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨k3, k4⟩ := key (1 / 3) (by norm_num) (by norm_num)
    by_cases h6 : a + b * Real.artanh (c * (1 / 2 / |c|)) = 0
    · refine ⟨1 / 3 / |c|, by positivity, k3, .inr ⟨fun h7 => ?_, hk⟩⟩
      have b0 : b ≠ 0 := fun b0 => by simp only [b0, zero_mul, add_zero] at h6 hy0; exact hy0 h6
      have h8 := Real.artanh_injOn ⟨k1.1, k1.2⟩ ⟨k3.1, k3.2⟩ (mul_left_cancel₀ b0 (show b * Real.artanh (c * (1 / 2 / |c|)) = b * Real.artanh (c * (1 / 3 / |c|)) by linarith))
      rcases k2 with ⟨e, h⟩ | ⟨e, h⟩ <;> rcases k4 with ⟨e', h'⟩ | ⟨e', h'⟩ <;> rw [e, e'] at h8 <;> norm_num at h8
    · exact ⟨1 / 2 / |c|, by positivity, k1, .inr ⟨h6, hk⟩⟩
  · rcases hq.resolve_left hk with h1 | h1
    · have h2 : ContinuousAt (fun z : ℝ => a + b * Real.artanh (c * z)) 0 := by
        have h3 : ContinuousAt Real.artanh (c * 0) := by
          rw [mul_zero]; exact continuousAt_real_artanh ⟨by norm_num, by norm_num⟩
        exact continuousAt_const.add (continuousAt_const.mul (ContinuousAt.comp (g := Real.artanh) (f := fun z : ℝ => c * z) h3 (by fun_prop)))
      have h3 := h2.eventually (lt_mem_nhds (show 0 < a + b * Real.artanh (c * 0) by simpa using h1))
      have h5 : ContinuousAt (fun z : ℝ => c * z) 0 := by fun_prop
      have h6 := h5.eventually (Ioo_mem_nhds (show (-1 : ℝ) < c * 0 by simp) (show c * 0 < (1 : ℝ) by simp))
      obtain ⟨z, h4, h5⟩ := (((h3.and h6).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Set.Ioi 0)).exists
      exact ⟨z, h5, h4.2, .inl h4.1⟩
    · have b0 : b ≠ 0 := left_ne_zero_of_mul h1.ne'
      have hb := abs_pos.2 b0
      have ha := abs_nonneg a
      have h3 := neg_abs_le a
      set u := |a| / |b| + 1
      have hu : 0 < u := by positivity
      have h2 : Real.tanh u < 1 := Real.tanh_lt_one u
      have h4 : 0 < Real.tanh u := by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 hu) (Real.cosh_pos _)
      obtain ⟨k1, k2⟩ := key _ h4 h2
      refine ⟨Real.tanh u / |c|, by positivity, k1, .inl ?_⟩
      have h5 : |b| * u = |a| + |b| := by simp only [u]; field_simp
      rcases k2 with ⟨e, h⟩ | ⟨e, h⟩
      · have hb' : 0 < b := (pos_iff_pos_of_mul_pos h1).2 h
        rw [e, Real.artanh_tanh]; rw [abs_of_pos hb'] at h5; linarith
      · have hb' : b < 0 := (neg_iff_neg_of_mul_pos h1).2 h
        rw [e, ← Real.tanh_neg, Real.artanh_tanh]; rw [abs_of_neg hb'] at h5; linarith

/-- `a + b log(c z)` is positive for some `z > 0`, if `c > 0` and it has a value other than 0 for `b = 0`. -/
theorem exists_pos_log {a b c p y : ℝ} (hc : 0 < c) (h : 0 < a + b * Real.log (c * y) ∨ a + b * Real.log (c * y) ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ z : ℝ, 0 < z ∧ 0 < c * z ∧ (0 < a + b * Real.log (c * z) ∨ a + b * Real.log (c * z) ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  by_cases b0 : b = 0
  · subst b0
    exact ⟨1, one_pos, by simpa using hc, by simpa only [zero_mul] using h⟩
  · refine ⟨Real.exp ((1 - a) / b) / c, by positivity, by positivity, .inl ?_⟩
    rw [mul_div_cancel₀ _ hc.ne', Real.log_exp, mul_div_cancel₀ _ b0]
    linarith

theorem eventually_real_log {a b c p y : ℝ} (h : 0 < c * y ∧ (0 < a + b * Real.log (c * y) ∨ a + b * Real.log (c * y) ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    ∀ᶠ y in 𝓝 y, 0 < c * y ∧ (0 < a + b * Real.log (c * y) ∨ a + b * Real.log (c * y) ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  have h1 : ContinuousAt (fun y : ℝ => c * y) y := by fun_prop
  exact (h1.eventually (lt_mem_nhds h.1)).and (eventually_real_power_base (continuousAt_const.add (continuousAt_const.mul (h1.log h.1.ne'))) h.2)

/-- A second factor `(f + g v^s)^r` leaves a point `v > 0`, if `r` is an integer or `f > 0` and `g ≥ 0`. -/
theorem exists_pos_near_with_real_binomial {n s r f g t : ℝ} (n0 : n ≠ 0) {G : ℝ → Prop} (hG : ∀ y, G y → ∀ᶠ y in 𝓝 y, G y) (h : ∃ z : ℝ, 0 < z ∧ G z)
    (hf : (∃ k : ℤ, r = k) ∨ 0 < f) (hg : (∃ k : ℤ, r = k) ∨ 0 ≤ g)
    (h1 : 0 < f + g * t ^ s ∨ f + g * t ^ s ≠ 0 ∧ ∃ k : ℤ, r = k) :
    ∃ v₀ : ℝ, ∀ᶠ v in 𝓝 v₀, 0 < v ∧ (0 < f + g * v ^ s ∨ f + g * v ^ s ≠ 0 ∧ ∃ k : ℤ, r = k) ∧ G (v ^ n) := by
  obtain ⟨z, hz, h2⟩ := h
  obtain ⟨v₀, h3⟩ := exists_pos_near_of_pos_value n0 ⟨z, hz, hG _ h2⟩
  by_cases hr : ∃ k : ℤ, r = k
  · have hv : ∃ v : ℝ, 0 < v ∧ f * v ^ (0 : ℝ) + g * v ^ s ≠ 0 := by
      simp only [Real.rpow_zero, mul_one]
      have h4 : f + g * t ^ s ≠ 0 := h1.elim (fun h => h.ne') fun h => h.1
      by_cases h5 : f + g * (1 : ℝ) ^ s = 0
      · refine ⟨2, two_pos, fun h6 => ?_⟩
        rw [Real.one_rpow, mul_one] at h5
        by_cases g0 : g = 0
        · exact h4 (by rw [g0, zero_mul]; linarith)
        have h7 : (2 : ℝ) ^ s = 1 := mul_left_cancel₀ g0 (by linarith)
        have h8 := congrArg Real.log h7
        rw [Real.log_rpow two_pos, Real.log_one] at h8
        have s0 : s = 0 := (mul_eq_zero.1 h8).resolve_right (Real.log_pos one_lt_two).ne'
        exact h4 (by rw [s0, Real.rpow_zero]; linarith)
      · exact ⟨1, one_pos, h5⟩
    have h5 := eventually_nhdsNE_real_power_sum_ne h3.self_of_nhds.1 hv
    simp only [Real.rpow_zero, mul_one] at h5
    obtain ⟨w, h6, h7⟩ := ((h3.eventually_nhds.filter_mono nhdsWithin_le_nhds).and h5).exists
    have hw := h6.self_of_nhds.1
    refine ⟨w, ?_⟩
    have h8 : ContinuousAt (fun v : ℝ => f + g * v ^ s) w := continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl hw.ne')))
    filter_upwards [h6, h8.eventually_ne h7] with v h9 h10 using ⟨h9.1, .inr ⟨h10, hr⟩, h9.2⟩
  · exact ⟨v₀, h3.mono fun v h => ⟨h.1, .inl (add_pos_of_pos_of_nonneg (hf.resolve_left hr) (mul_nonneg (hg.resolve_left hr) (Real.rpow_pos_of_pos h.1 _).le)), h.2⟩⟩

/-- Where `a + b log(c (d + e y)^p)` has a value. -/
def LogOfPowerDefined (a b c d e p q y : ℝ) : Prop :=
  ((0 < d + e * y ∨ d + e * y ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ 0 < c * (d + e * y) ^ p) ∧
    (0 < a + b * Real.log (c * (d + e * y) ^ p) ∨ a + b * Real.log (c * (d + e * y) ^ p) ≠ 0 ∧ ∃ k : ℤ, q = k)

theorem LogOfPowerDefined.eventually {a b c d e p q y : ℝ} (h : LogOfPowerDefined a b c d e p q y) : ∀ᶠ y in 𝓝 y, LogOfPowerDefined a b c d e p q y := by
  have h1 : ContinuousAt (fun y : ℝ => d + e * y) y := by fun_prop
  have h0 : d + e * y ≠ 0 := h.1.1.elim (fun h => h.ne') fun h => h.1
  have h2 : ContinuousAt (fun y : ℝ => c * (d + e * y) ^ p) y := continuousAt_const.mul (h1.rpow continuousAt_const (.inl h0))
  exact ((eventually_real_power_base h1 h.1.1).and (h2.eventually (lt_mem_nhds h.1.2))).and
    (eventually_real_power_base (continuousAt_const.add (continuousAt_const.mul (h2.log h.1.2.ne'))) h.2)

/-- `(a + b log(c (d + e y)^p))^q` has a value for some `y > 0` if it has one anywhere, `c > 0`, `d > 0` or `e > 0`, and `q` is an integer, or the base is positive at `y = 0`, or `e b p > 0`. -/
theorem exists_pos_log_of_power {a b c d e p q y : ℝ} (hc : 0 < c) (hde : 0 < d ∨ 0 < e)
    (hq : (∃ k : ℤ, q = k) ∨ (((0 < d ∨ d ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ 0 < c * d ^ p) ∧ 0 < a + b * Real.log (c * d ^ p)) ∨ 0 < e * b * p)
    (h : LogOfPowerDefined a b c d e p q y) : ∃ z : ℝ, 0 < z ∧ LogOfPowerDefined a b c d e p q z := by
  by_cases e0 : e = 0
  · subst e0
    exact ⟨1, one_pos, by simpa only [LogOfPowerDefined, zero_mul] using h⟩
  have hy0 : a + b * Real.log (c * (d + e * y) ^ p) ≠ 0 := h.2.elim (fun h => h.ne') fun h => h.1
  have hw : ∀ z : ℝ, 0 < d + e * z → Real.log (c * (d + e * z) ^ p) = Real.log c + p * Real.log (d + e * z) := fun z hz => by
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hz _).ne', Real.log_rpow hz]
  rcases hq with hq | hq | hq
  · obtain ⟨z₁, z₂, h1, h2, h3, h4, h5⟩ : ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ 0 < z₂ ∧ 0 < d + e * z₁ ∧ 0 < d + e * z₂ ∧ z₁ ≠ z₂ := by
      rcases hde with hd | he
      · have h6 : ContinuousAt (fun z : ℝ => d + e * z) 0 := by fun_prop
        have h7 := h6.eventually (lt_mem_nhds (show 0 < d + e * 0 by simpa using hd))
        obtain ⟨ε, hε, h8⟩ := Metric.eventually_nhds_iff.1 h7
        exact ⟨ε / 2, ε / 3, by positivity, by positivity, h8 (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith),
          h8 (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith), by intro h; linarith⟩
      · have h6 := neg_abs_le d
        refine ⟨(|d| + 1) / e, (|d| + 2) / e, by positivity, by positivity, by rw [mul_div_cancel₀ _ e0]; linarith, by rw [mul_div_cancel₀ _ e0]; linarith, fun h => ?_⟩
        have := (div_left_inj₀ e0).1 h
        linarith
    have h0 : ∀ z, 0 < d + e * z → a + b * Real.log (c * (d + e * z) ^ p) ≠ 0 → LogOfPowerDefined a b c d e p q z := fun z hz h =>
      ⟨⟨.inl hz, mul_pos hc (Real.rpow_pos_of_pos hz _)⟩, .inr ⟨h, hq⟩⟩
    by_cases h6 : a + b * Real.log (c * (d + e * z₁) ^ p) = 0
    · refine ⟨z₂, h2, h0 _ h4 fun h7 => ?_⟩
      have b0 : b ≠ 0 := fun b0 => by simp only [b0, zero_mul, add_zero] at h6 hy0; exact hy0 h6
      have p0 : p ≠ 0 := fun p0 => by simp only [p0, Real.rpow_zero, mul_one] at h6 hy0; exact hy0 h6
      rw [hw _ h3] at h6
      rw [hw _ h4] at h7
      have h8 : Real.log (d + e * z₁) = Real.log (d + e * z₂) := mul_left_cancel₀ (mul_ne_zero b0 p0) (by linarith)
      have h9 := Real.log_injOn_pos (Set.mem_Ioi.2 h3) (Set.mem_Ioi.2 h4) h8
      exact h5 (mul_left_cancel₀ e0 (by linarith))
    · exact ⟨z₁, h1, h0 _ h3 h6⟩
  · have h1 := LogOfPowerDefined.eventually (a := a) (b := b) (c := c) (d := d) (e := e) (p := p) (q := q) (y := 0) (by simpa only [LogOfPowerDefined, mul_zero, add_zero] using ⟨hq.1, .inl hq.2⟩)
    obtain ⟨z, h4, h5⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Set.Ioi 0)).exists
    exact ⟨z, h5, h4⟩
  · have hbp : b * p ≠ 0 := fun h => by rw [mul_assoc, h, mul_zero] at hq; exact lt_irrefl _ hq
    have hbp' := abs_pos.2 hbp
    set m := a + b * Real.log c
    have hm := neg_abs_le m
    have hm' := abs_nonneg m
    have h1 : |b * p| * ((|m| + 1) / |b * p|) = |m| + 1 := by field_simp
    have h2 : 0 < (|m| + 1) / |b * p| := by positivity
    suffices h3 : ∃ u : ℝ, 0 < (Real.exp u - d) / e ∧ 0 < m + b * p * u by
      obtain ⟨u, h3, h4⟩ := h3
      have h5 : d + e * ((Real.exp u - d) / e) = Real.exp u := by rw [mul_div_cancel₀ _ e0]; ring
      have h6 : 0 < d + e * ((Real.exp u - d) / e) := by rw [h5]; exact Real.exp_pos u
      refine ⟨_, h3, ⟨.inl h6, mul_pos hc (Real.rpow_pos_of_pos h6 _)⟩, .inl ?_⟩
      rw [hw _ h6, h5, Real.log_exp]
      simp only [m] at h4
      linarith
    rw [mul_assoc] at hq
    rcases lt_or_gt_of_ne e0 with he | he
    · have hd : 0 < d := hde.resolve_right (by linarith)
      have h3 : b * p < 0 := (neg_iff_neg_of_mul_pos hq).1 he
      rw [abs_of_neg h3] at h1 h2 hbp'
      refine ⟨-((|m| + 1) / -(b * p)) - |Real.log d| - 1, div_pos_of_neg_of_neg ?_ he, ?_⟩
      · have h4 : -((|m| + 1) / -(b * p)) - |Real.log d| - 1 < Real.log d := by linarith [neg_abs_le (Real.log d)]
        linarith [(Real.lt_log_iff_exp_lt hd).1 h4]
      · nlinarith [mul_nonneg hbp'.le (abs_nonneg (Real.log d))]
    · have h3 : 0 < b * p := (pos_iff_pos_of_mul_pos hq).1 he
      rw [abs_of_pos h3] at h1 h2 hbp'
      refine ⟨(|m| + 1) / (b * p) + |d|, div_pos ?_ he, ?_⟩
      · linarith [Real.add_one_le_exp ((|m| + 1) / (b * p) + |d|), le_abs_self d]
      · nlinarith [mul_nonneg hbp'.le (abs_nonneg d)]

theorem exists_pos_near_of_arctan {a b c n p t : ℝ} (hp : (∃ k : ℤ, p = k) ∨ 0 ≤ a) (hq : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b * c)
    (h : 0 < a + b * Real.arctan (c * t ^ n) ∨ a + b * Real.arctan (c * t ^ n) ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (0 < a + b * Real.arctan (c * v ^ n) ∨ a + b * Real.arctan (c * v ^ n) ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  refine exists_pos_near_of_value_of_rpow (G := fun y => 0 < a + b * Real.arctan (c * y) ∨ a + b * Real.arctan (c * y) ≠ 0 ∧ ∃ k : ℤ, p = k) h fun y hy => ?_
  obtain ⟨z, h1, h2⟩ := exists_pos_arctan hp hq hy
  exact ⟨z, h1, eventually_real_power_base (g := fun y => a + b * Real.arctan (c * y)) (by fun_prop) h2⟩

/-- The same for `arccot(c y) = arctan(1/(c y))`. -/
theorem exists_pos_near_of_arccot {a b c n p t : ℝ} (hp : (∃ k : ℤ, p = k) ∨ 0 ≤ a) (hq : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b * c)
    (h : ¬c * t ^ n = 0 ∧ (0 < a + b * Real.arctan (c * t ^ n)⁻¹ ∨ a + b * Real.arctan (c * t ^ n)⁻¹ ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ ¬c * v ^ n = 0 ∧ (0 < a + b * Real.arctan (c * v ^ n)⁻¹ ∨ a + b * Real.arctan (c * v ^ n)⁻¹ ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  refine exists_pos_near_of_value_of_rpow (G := fun y => ¬c * y = 0 ∧ (0 < a + b * Real.arctan (c * y)⁻¹ ∨ a + b * Real.arctan (c * y)⁻¹ ≠ 0 ∧ ∃ k : ℤ, p = k)) h fun y hy => ?_
  have c0 : c ≠ 0 := fun c0 => hy.1 (by rw [c0, zero_mul])
  have hq' : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b * c⁻¹ := hq.imp id fun h => h.imp id fun h => by
    rw [show b * c⁻¹ = b * c * (c⁻¹ * c⁻¹) by field_simp]; exact mul_pos h (mul_self_pos.2 (inv_ne_zero c0))
  obtain ⟨z, h1, h2⟩ := exists_pos_arctan (y := y⁻¹) hp hq' (by simpa only [mul_inv] using hy.2)
  have h3 : c * z⁻¹ ≠ 0 := mul_ne_zero c0 (inv_pos.2 h1).ne'
  have h4 : ContinuousAt (fun y : ℝ => c * y) z⁻¹ := by fun_prop
  refine ⟨z⁻¹, inv_pos.2 h1, (h4.eventually_ne h3).and (eventually_real_power_base (g := fun y => a + b * Real.arctan (c * y)⁻¹) ?_ (by simpa only [mul_inv, inv_inv] using h2))⟩
  exact continuousAt_const.add (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp (h4.inv₀ h3)))

theorem exists_pos_near_of_artanh {a b c n p t : ℝ} (hq : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b * c)
    (h : (-1 < c * t ^ n ∧ c * t ^ n < 1) ∧ (0 < a + b * Real.artanh (c * t ^ n) ∨ a + b * Real.artanh (c * t ^ n) ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (-1 < c * v ^ n ∧ c * v ^ n < 1) ∧ (0 < a + b * Real.artanh (c * v ^ n) ∨ a + b * Real.artanh (c * v ^ n) ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  refine exists_pos_near_of_value_of_rpow (G := fun y => (-1 < c * y ∧ c * y < 1) ∧ (0 < a + b * Real.artanh (c * y) ∨ a + b * Real.artanh (c * y) ≠ 0 ∧ ∃ k : ℤ, p = k)) h fun y hy => ?_
  obtain ⟨z, h1, h2, h3⟩ := exists_pos_artanh hq hy
  have h4 : ContinuousAt (fun y : ℝ => c * y) z := by fun_prop
  exact ⟨z, h1, (h4.eventually (Ioo_mem_nhds h2.1 h2.2)).and (eventually_real_power_base (g := fun y => a + b * Real.artanh (c * y))
    (continuousAt_const.add (continuousAt_const.mul (ContinuousAt.comp (g := Real.artanh) (f := fun y : ℝ => c * y) (continuousAt_real_artanh h2) h4))) h3)⟩

/-- The same for `arcoth(c y) = artanh(1/(c y))`. -/
theorem exists_pos_near_of_arcoth {a b c n p t : ℝ} (hq : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b * c)
    (h : ¬c * t ^ n = 0 ∧ (-1 < (c * t ^ n)⁻¹ ∧ (c * t ^ n)⁻¹ < 1) ∧ (0 < a + b * Real.artanh (c * t ^ n)⁻¹ ∨ a + b * Real.artanh (c * t ^ n)⁻¹ ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ ¬c * v ^ n = 0 ∧ (-1 < (c * v ^ n)⁻¹ ∧ (c * v ^ n)⁻¹ < 1) ∧ (0 < a + b * Real.artanh (c * v ^ n)⁻¹ ∨ a + b * Real.artanh (c * v ^ n)⁻¹ ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  refine exists_pos_near_of_value_of_rpow (G := fun y => ¬c * y = 0 ∧ (-1 < (c * y)⁻¹ ∧ (c * y)⁻¹ < 1) ∧ (0 < a + b * Real.artanh (c * y)⁻¹ ∨ a + b * Real.artanh (c * y)⁻¹ ≠ 0 ∧ ∃ k : ℤ, p = k)) h fun y hy => ?_
  have c0 : c ≠ 0 := fun c0 => hy.1 (by rw [c0, zero_mul])
  have hq' : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b * c⁻¹ := hq.imp id fun h => h.imp id fun h => by
    rw [show b * c⁻¹ = b * c * (c⁻¹ * c⁻¹) by field_simp]; exact mul_pos h (mul_self_pos.2 (inv_ne_zero c0))
  obtain ⟨z, h1, h2, h5⟩ := exists_pos_artanh (y := y⁻¹) hq' (by simpa only [mul_inv] using hy.2)
  have h3 : c * z⁻¹ ≠ 0 := mul_ne_zero c0 (inv_pos.2 h1).ne'
  have h4 : ContinuousAt (fun y : ℝ => c * y) z⁻¹ := by fun_prop
  have h6 : (c * z⁻¹)⁻¹ = c⁻¹ * z := by rw [mul_inv, inv_inv]
  have h7 : ContinuousAt (fun y : ℝ => (c * y)⁻¹) z⁻¹ := h4.inv₀ h3
  refine ⟨z⁻¹, inv_pos.2 h1, (h4.eventually_ne h3).and ((h7.eventually (Ioo_mem_nhds (show -1 < (c * z⁻¹)⁻¹ by rw [h6]; exact h2.1) (show (c * z⁻¹)⁻¹ < 1 by rw [h6]; exact h2.2))).and
    (eventually_real_power_base (g := fun y => a + b * Real.artanh (c * y)⁻¹) ?_ (by simpa only [h6] using h5)))⟩
  exact continuousAt_const.add (continuousAt_const.mul (ContinuousAt.comp (g := Real.artanh) (f := fun y : ℝ => (c * y)⁻¹) (continuousAt_real_artanh (by rw [h6]; exact h2)) h7))

/-- Near `v = i`, `1/(2 v^2)` is near `-1/2`, where `arctan` and `arctanh` have a value over ℂ. -/
theorem eventually_inv_two_mul_sq_near_I : ∀ᶠ v in 𝓝 Complex.I, v ≠ 0 ∧ 1 + ((2 * v ^ (2 : ℂ))⁻¹) ^ 2 ∈ Complex.slitPlane ∧ 1 + (2 * v ^ (2 : ℂ))⁻¹ ∈ Complex.slitPlane ∧ 1 - (2 * v ^ (2 : ℂ))⁻¹ ∈ Complex.slitPlane := by
  simp only [Complex.cpow_ofNat]
  have h : ContinuousAt (fun v : ℂ => (2 * v ^ 2)⁻¹) Complex.I := ContinuousAt.inv₀ (by fun_prop) (by simp)
  have e : (2 * Complex.I ^ 2)⁻¹ = (-(1 / 2) : ℂ) := by rw [Complex.I_sq]; norm_num
  have o := Complex.isOpen_slitPlane
  refine Filter.Eventually.and (isOpen_ne.mem_nhds Complex.I_ne_zero) ?_
  exact ((continuousAt_const.add (h.pow 2)).eventually (o.mem_nhds (show 1 + ((2 * Complex.I ^ 2)⁻¹) ^ 2 ∈ Complex.slitPlane by rw [e]; left; norm_num))).and
    (((continuousAt_const.add h).eventually (o.mem_nhds (show 1 + (2 * Complex.I ^ 2)⁻¹ ∈ Complex.slitPlane by rw [e]; left; norm_num))).and
      ((continuousAt_const.sub h).eventually (o.mem_nhds (show 1 - (2 * Complex.I ^ 2)⁻¹ ∈ Complex.slitPlane by rw [e]; left; norm_num))))

end OSR.Toolkit
