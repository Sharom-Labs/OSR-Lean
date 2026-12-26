module

public import OSR.Interp
import OSR.Core.FractionalEntry
import OSR.Toolkit.PositivePointsOfProducts

/-!
# Points `x > 0` where `(a + b F(c + d x^n))^p` has a value

`F` is a trigonometric or hyperbolic function. If such a power has a value anywhere, it has one at some `x > 0`

* always, if `F` has the period `2 π`: `exists_pos_near_of_periodic`;
* for an integer `p`, or if the base is positive somewhere for `x > 0`, if `F` is `sinh`, `cosh`, `tanh`, `coth`, `sech` or `csch`: `exists_pos_near_of_injective`.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- If a condition on `y = t^n` holds at some `t`, and each `y` with it has a positive `z` that has it with a neighborhood, there is an `s` near which `v > 0` and `v^n` has it. `n` may be 0. -/
theorem exists_pos_near_of_value_of_rpow {n t : ℝ} {G : ℝ → Prop} (h : G (t ^ n)) (hG : ∀ y, G y → ∃ z : ℝ, 0 < z ∧ ∀ᶠ y in 𝓝 z, G y) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ G (v ^ n) := by
  by_cases n0 : n = 0
  · subst n0
    exact ⟨1, (lt_mem_nhds one_pos).mono fun v hv => ⟨hv, by simpa only [Real.rpow_zero] using h⟩⟩
  · exact exists_pos_near_of_pos_value n0 (hG _ h)

/-- Where the base of a real power has a value for the exponent `p`, it has one near by. -/
theorem eventually_real_power_base {g : ℝ → ℝ} {p y : ℝ} (hg : ContinuousAt g y) (h : 0 < g y ∨ g y ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∀ᶠ v in 𝓝 y, 0 < g v ∨ g v ≠ 0 ∧ ∃ k : ℤ, p = k := by
  rcases h with h | ⟨h, k⟩
  · exact (hg.eventually (lt_mem_nhds h)).mono fun _ h => .inl h
  · exact (hg.eventually_ne h).mono fun _ h => .inr ⟨h, k⟩

/-- `F` is continuous where `D` holds, and `D` holds on an open set. -/
def ContinuousWhereDefined (D : ℝ → Prop) (F : ℝ → ℝ) : Prop := ∀ u, D u → ContinuousAt F u ∧ ∀ᶠ v in 𝓝 u, D v

theorem ContinuousWhereDefined.eventually_power {D : ℝ → Prop} {F : ℝ → ℝ} (hF : ContinuousWhereDefined D F) {a b c d p y : ℝ}
    (h : D (c + d * y) ∧ (0 < a + b * F (c + d * y) ∨ a + b * F (c + d * y) ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    ∀ᶠ y in 𝓝 y, D (c + d * y) ∧ (0 < a + b * F (c + d * y) ∨ a + b * F (c + d * y) ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  have hl : ContinuousAt (fun y : ℝ => c + d * y) y := by fun_prop
  obtain ⟨h1, h2⟩ := hF _ h.1
  have h3 : ContinuousAt (fun y => F (c + d * y)) y := ContinuousAt.comp (g := F) (f := fun y : ℝ => c + d * y) h1 hl
  exact (hl.eventually h2).and (eventually_real_power_base (continuousAt_const.add (continuousAt_const.mul h3)) h.2)

/-- For a function of period `2π`, `(a + b F(c + d y))^p` has a value for some `y > 0` if it has one anywhere. -/
theorem exists_pos_near_of_periodic {D : ℝ → Prop} {F : ℝ → ℝ} (hF : ContinuousWhereDefined D F) (hD : ∀ (u : ℝ) (k : ℤ), D u → D (u + k * (2 * Real.pi)))
    (hp : ∀ (u : ℝ) (k : ℤ), F (u + k * (2 * Real.pi)) = F u) {a b c d n p t : ℝ}
    (h : D (c + d * t ^ n) ∧ (0 < a + b * F (c + d * t ^ n) ∨ a + b * F (c + d * t ^ n) ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ D (c + d * v ^ n) ∧ (0 < a + b * F (c + d * v ^ n) ∨ a + b * F (c + d * v ^ n) ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  refine exists_pos_near_of_value_of_rpow (G := fun y => D (c + d * y) ∧ (0 < a + b * F (c + d * y) ∨ a + b * F (c + d * y) ≠ 0 ∧ ∃ k : ℤ, p = k)) h fun y hy => ?_
  suffices h1 : ∃ z : ℝ, 0 < z ∧ D (c + d * z) ∧ (0 < a + b * F (c + d * z) ∨ a + b * F (c + d * z) ≠ 0 ∧ ∃ k : ℤ, p = k) by
    obtain ⟨z, hz, h2⟩ := h1
    exact ⟨z, hz, hF.eventually_power h2⟩
  by_cases d0 : d = 0
  · subst d0
    exact ⟨1, one_pos, by simpa only [zero_mul] using hy⟩
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 < y + k * (2 * Real.pi / d) := by
    rcases lt_or_gt_of_ne d0 with hd | hd
    · obtain ⟨k, hk⟩ := exists_int_lt (-y / (2 * Real.pi / d))
      have h2 : 2 * Real.pi / d < 0 := div_neg_of_pos_of_neg (by positivity) hd
      exact ⟨k, by linarith [(lt_div_iff_of_neg h2).1 hk]⟩
    · obtain ⟨k, hk⟩ := exists_int_gt (-y / (2 * Real.pi / d))
      have h2 : 0 < 2 * Real.pi / d := by positivity
      exact ⟨k, by linarith [(div_lt_iff₀ h2).1 hk]⟩
  have e : c + d * (y + k * (2 * Real.pi / d)) = c + d * y + k * (2 * Real.pi) := by field_simp; ring
  exact ⟨_, hk, by rw [e]; exact hD _ k hy.1, by rw [e, hp]; exact hy.2⟩

/-- For a function that takes no value at two points of different absolute value, such as `sinh`, `cosh` or `coth`: `(a + b F(c + d y))^p` has a value for some `y > 0` if it has one anywhere
and `p` is an integer, or if the base is positive at a `y > 0`, or in the limit at `y = 0`. -/
theorem exists_pos_near_of_injective {D : ℝ → Prop} {F : ℝ → ℝ} (hF : ContinuousWhereDefined D F) (hD : ∀ u : ℝ, u ≠ 0 → D u)
    (hi : ∀ u v : ℝ, D u → D v → F u = F v → |u| = |v|) {a b c d n p t : ℝ}
    (hp : (∃ k : ℤ, p = k) ∨ (D c ∧ 0 < a + b * F c) ∨ (d ≠ 0 → ∃ z : ℝ, 0 < z ∧ D (c + d * z) ∧ 0 < a + b * F (c + d * z)))
    (h : D (c + d * t ^ n) ∧ (0 < a + b * F (c + d * t ^ n) ∨ a + b * F (c + d * t ^ n) ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ D (c + d * v ^ n) ∧ (0 < a + b * F (c + d * v ^ n) ∨ a + b * F (c + d * v ^ n) ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  refine exists_pos_near_of_value_of_rpow (G := fun y => D (c + d * y) ∧ (0 < a + b * F (c + d * y) ∨ a + b * F (c + d * y) ≠ 0 ∧ ∃ k : ℤ, p = k)) h fun y hy => ?_
  suffices h1 : ∃ z : ℝ, 0 < z ∧ D (c + d * z) ∧ (0 < a + b * F (c + d * z) ∨ a + b * F (c + d * z) ≠ 0 ∧ ∃ k : ℤ, p = k) by
    obtain ⟨z, hz, h2⟩ := h1
    exact ⟨z, hz, hF.eventually_power h2⟩
  by_cases d0 : d = 0
  · subst d0
    exact ⟨1, one_pos, by simpa only [zero_mul] using hy⟩
  rcases hp with hp | ⟨h1, h2⟩ | hp
  · have hy0 : a + b * F (c + d * y) ≠ 0 := hy.2.elim (fun h => h.ne') fun h => h.1
    obtain ⟨z₁, z₂, h1, h2, h3, h4, h5⟩ : ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ 0 < z₂ ∧ c + d * z₁ ≠ 0 ∧ c + d * z₂ ≠ 0 ∧ |c + d * z₁| ≠ |c + d * z₂| := by
      have hc := neg_abs_le c
      have hc' := le_abs_self c
      have hd := abs_pos.2 d0
      refine ⟨(|c| + 1) / |d|, (|c| + 2) / |d|, by positivity, by positivity, ?_⟩
      rcases lt_or_gt_of_ne d0 with hd | hd
      · have e1 : d * ((|c| + 1) / |d|) = -(|c| + 1) := by rw [abs_of_neg hd]; field_simp
        have e2 : d * ((|c| + 2) / |d|) = -(|c| + 2) := by rw [abs_of_neg hd]; field_simp
        rw [e1, e2, abs_of_neg (by linarith : c + -(|c| + 1) < 0), abs_of_neg (by linarith : c + -(|c| + 2) < 0)]
        exact ⟨by linarith, by linarith, by intro h; linarith⟩
      · have e1 : d * ((|c| + 1) / |d|) = |c| + 1 := by rw [abs_of_pos hd]; field_simp
        have e2 : d * ((|c| + 2) / |d|) = |c| + 2 := by rw [abs_of_pos hd]; field_simp
        rw [e1, e2, abs_of_pos (by linarith : 0 < c + (|c| + 1)), abs_of_pos (by linarith : 0 < c + (|c| + 2))]
        exact ⟨by linarith, by linarith, by intro h; linarith⟩
    by_cases h6 : a + b * F (c + d * z₁) = 0
    · refine ⟨z₂, h2, hD _ h4, .inr ⟨fun h7 => ?_, hp⟩⟩
      have b0 : b ≠ 0 := fun b0 => by simp only [b0, zero_mul, add_zero] at h6 hy0; exact hy0 h6
      exact h5 (hi _ _ (hD _ h3) (hD _ h4) (mul_left_cancel₀ b0 (by linarith)))
    · exact ⟨z₁, h1, hD _ h3, .inr ⟨h6, hp⟩⟩
  · have h3 := hF.eventually_power (a := a) (b := b) (c := c) (d := d) (p := p) (y := 0) (by simpa only [mul_zero, add_zero] using ⟨h1, .inl h2⟩)
    obtain ⟨z, h4, h5⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Set.Ioi 0)).exists
    exact ⟨z, h5, h4⟩
  · obtain ⟨z, h1, h2, h3⟩ := hp d0
    exact ⟨z, h1, h2, .inl h3⟩

/-- `a + b sinh(c + d z)` is positive for some `z > 0` if `b d > 0`. -/
theorem exists_pos_sinh {a b c d : ℝ} (h : 0 < b * d) : ∃ z : ℝ, 0 < z ∧ True ∧ 0 < a + b * Real.sinh (c + d * z) := by
  have h1 := neg_abs_le c
  have h2 := le_abs_self c
  have h3 := neg_abs_le a
  have ha := abs_nonneg a
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hb, hd⟩ | ⟨hb, hd⟩
  · refine ⟨(|c| + |a| / b + 1) / d, by positivity, trivial, ?_⟩
    have e : d * ((|c| + |a| / b + 1) / d) = |c| + |a| / b + 1 := by field_simp
    have h4 : 0 ≤ |a| / b := by positivity
    have h5 := Real.self_le_sinh_iff.2 (show 0 ≤ c + d * ((|c| + |a| / b + 1) / d) by rw [e]; linarith)
    have h6 : |a| / b + 1 ≤ Real.sinh (c + d * ((|c| + |a| / b + 1) / d)) := le_trans (by rw [e]; linarith) h5
    have h7 := mul_le_mul_of_nonneg_left h6 hb.le
    have h8 : b * (|a| / b + 1) = |a| + b := by field_simp
    linarith
  · refine ⟨(|c| + |a| / (-b) + 1) / (-d), div_pos (by have := div_nonneg ha (neg_pos.2 hb).le; positivity) (neg_pos.2 hd), trivial, ?_⟩
    have e : d * ((|c| + |a| / (-b) + 1) / (-d)) = -(|c| + |a| / (-b) + 1) := by rw [div_neg, mul_neg, mul_div_cancel₀ _ hd.ne]
    have h4 : 0 ≤ |a| / (-b) := div_nonneg ha (neg_pos.2 hb).le
    have h5 := Real.sinh_le_self_iff.2 (show c + d * ((|c| + |a| / (-b) + 1) / (-d)) ≤ 0 by rw [e]; linarith)
    have h6 : Real.sinh (c + d * ((|c| + |a| / (-b) + 1) / (-d))) ≤ -(|a| / (-b) + 1) := le_trans h5 (by rw [e]; linarith)
    have h7 := mul_le_mul_of_nonpos_left h6 hb.le
    have h8 : b * -(|a| / (-b) + 1) = |a| + -b := by rw [mul_neg, ← neg_mul, mul_add, mul_div_cancel₀ _ (neg_pos.2 hb).ne', mul_one]
    linarith

/-- `a + b cosh(c + d z)` is positive for some `z > 0` if `b > 0` and `d ≠ 0`. -/
theorem exists_pos_cosh {a b c d : ℝ} (h : 0 < b) (d0 : d ≠ 0) : ∃ z : ℝ, 0 < z ∧ True ∧ 0 < a + b * Real.cosh (c + d * z) := by
  have h3 := neg_abs_le a
  have ha := abs_nonneg a
  have hd := abs_pos.2 d0
  refine ⟨(|c| + |a| / b) / |d| + 1, by positivity, trivial, ?_⟩
  set u := c + d * ((|c| + |a| / b) / |d| + 1) with hu
  have h1 : |a| / b ≤ |u| := by
    have e : |d * ((|c| + |a| / b) / |d| + 1)| = |c| + |a| / b + |d| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (|c| + |a| / b) / |d| + 1)]; field_simp
    have h2 := abs_sub_abs_le_abs_sub (d * ((|c| + |a| / b) / |d| + 1)) (-c)
    rw [abs_neg, e, show d * ((|c| + |a| / b) / |d| + 1) - -c = u by rw [hu]; ring] at h2
    linarith
  have h4 : |a| / b < Real.cosh u := by
    rw [← Real.cosh_abs]
    exact lt_of_le_of_lt (h1.trans (Real.self_le_sinh_iff.2 (abs_nonneg u))) (Real.sinh_lt_cosh _)
  have h5 := mul_lt_mul_of_pos_left h4 h
  have h6 : b * (|a| / b) = |a| := by field_simp
  linarith

/-- `sin`, `cos`, `tan`, `cot`, `sec` and `csc` in the form that `exists_pos_near_of_periodic` uses, and the hyperbolic functions for `exists_pos_near_of_injective`. -/
theorem continuousWhereDefined_sin : ContinuousWhereDefined (fun _ => True) Real.sin := fun _ _ => ⟨Real.continuous_sin.continuousAt, .of_forall fun _ => trivial⟩
theorem continuousWhereDefined_cos : ContinuousWhereDefined (fun _ => True) Real.cos := fun _ _ => ⟨Real.continuous_cos.continuousAt, .of_forall fun _ => trivial⟩
theorem continuousWhereDefined_tan : ContinuousWhereDefined (fun u => Real.cos u ≠ 0) Real.tan := fun _ h => ⟨Real.continuousAt_tan.2 h, Real.continuous_cos.continuousAt.eventually_ne h⟩
theorem continuousWhereDefined_cot : ContinuousWhereDefined (fun u => Real.sin u ≠ 0) Real.cot := fun _ h =>
  ⟨(Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt h).congr (.of_forall fun v => (Real.cot_eq_cos_div_sin v).symm), Real.continuous_sin.continuousAt.eventually_ne h⟩
theorem continuousWhereDefined_sec : ContinuousWhereDefined (fun u => Real.cos u ≠ 0) RealFunctions.sec := fun _ h =>
  ⟨continuousAt_const.div Real.continuous_cos.continuousAt h, Real.continuous_cos.continuousAt.eventually_ne h⟩
theorem continuousWhereDefined_csc : ContinuousWhereDefined (fun u => Real.sin u ≠ 0) RealFunctions.csc := fun _ h =>
  ⟨continuousAt_const.div Real.continuous_sin.continuousAt h, Real.continuous_sin.continuousAt.eventually_ne h⟩
theorem continuousWhereDefined_sinh : ContinuousWhereDefined (fun _ => True) Real.sinh := fun _ _ => ⟨Real.continuous_sinh.continuousAt, .of_forall fun _ => trivial⟩
theorem continuousWhereDefined_cosh : ContinuousWhereDefined (fun _ => True) Real.cosh := fun _ _ => ⟨Real.continuous_cosh.continuousAt, .of_forall fun _ => trivial⟩
theorem continuous_real_tanh : Continuous Real.tanh :=
  (Real.continuous_sinh.div Real.continuous_cosh fun v => (Real.cosh_pos v).ne').congr fun v => (Real.tanh_eq_sinh_div_cosh v).symm
theorem continuousWhereDefined_tanh : ContinuousWhereDefined (fun _ => True) Real.tanh := fun _ _ => ⟨continuous_real_tanh.continuousAt, .of_forall fun _ => trivial⟩
theorem continuousWhereDefined_coth : ContinuousWhereDefined (fun u => Real.sinh u ≠ 0) RealFunctions.coth := fun u h =>
  ⟨continuousAt_const.div continuous_real_tanh.continuousAt (show Real.tanh u ≠ 0 by rw [Real.tanh_eq_sinh_div_cosh]; exact div_ne_zero h (Real.cosh_pos u).ne'), Real.continuous_sinh.continuousAt.eventually_ne h⟩
theorem continuousWhereDefined_sech : ContinuousWhereDefined (fun _ => True) RealFunctions.sech := fun u _ =>
  ⟨continuousAt_const.div Real.continuous_cosh.continuousAt (Real.cosh_pos u).ne', .of_forall fun _ => trivial⟩
theorem continuousWhereDefined_csch : ContinuousWhereDefined (fun u => Real.sinh u ≠ 0) RealFunctions.csch := fun _ h =>
  ⟨continuousAt_const.div Real.continuous_sinh.continuousAt h, Real.continuous_sinh.continuousAt.eventually_ne h⟩

theorem abs_eq_of_cosh_eq {u v : ℝ} (h : Real.cosh u = Real.cosh v) : |u| = |v| := le_antisymm (Real.cosh_le_cosh.1 h.le) (Real.cosh_le_cosh.1 h.ge)

/-- The periods, and that `sinh`, `cosh` and so on take no value at two points of different absolute value. -/
theorem real_tan_add_int_mul_two_pi (u : ℝ) (k : ℤ) : Real.tan (u + k * (2 * Real.pi)) = Real.tan u := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, ← Real.tan_eq_sin_div_cos]
theorem real_cot_add_int_mul_two_pi (u : ℝ) (k : ℤ) : Real.cot (u + k * (2 * Real.pi)) = Real.cot u := by
  rw [Real.cot_eq_cos_div_sin, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, ← Real.cot_eq_cos_div_sin]
theorem real_sec_add_int_mul_two_pi (u : ℝ) (k : ℤ) : RealFunctions.sec (u + k * (2 * Real.pi)) = RealFunctions.sec u := by
  simp only [RealFunctions.sec, Real.cos_add_int_mul_two_pi]
theorem real_csc_add_int_mul_two_pi (u : ℝ) (k : ℤ) : RealFunctions.csc (u + k * (2 * Real.pi)) = RealFunctions.csc u := by
  simp only [RealFunctions.csc, Real.sin_add_int_mul_two_pi]
theorem real_cos_ne_zero_add (u : ℝ) (k : ℤ) (h : Real.cos u ≠ 0) : Real.cos (u + k * (2 * Real.pi)) ≠ 0 := by rwa [Real.cos_add_int_mul_two_pi]
theorem real_sin_ne_zero_add (u : ℝ) (k : ℤ) (h : Real.sin u ≠ 0) : Real.sin (u + k * (2 * Real.pi)) ≠ 0 := by rwa [Real.sin_add_int_mul_two_pi]

theorem abs_eq_of_sinh_eq (u v : ℝ) (_ : True) (_ : True) (h : Real.sinh u = Real.sinh v) : |u| = |v| := congrArg _ (Real.sinh_injective h)
theorem abs_eq_of_cosh_eq' (u v : ℝ) (_ : True) (_ : True) (h : Real.cosh u = Real.cosh v) : |u| = |v| := abs_eq_of_cosh_eq h
theorem abs_eq_of_tanh_eq (u v : ℝ) (_ : True) (_ : True) (h : Real.tanh u = Real.tanh v) : |u| = |v| := congrArg _ (Real.tanh_injective h)
theorem abs_eq_of_sech_eq (u v : ℝ) (_ : True) (_ : True) (h : RealFunctions.sech u = RealFunctions.sech v) : |u| = |v| :=
  abs_eq_of_cosh_eq (inv_injective (by simpa only [RealFunctions.sech, one_div] using h))
theorem abs_eq_of_coth_eq (u v : ℝ) (_ : Real.sinh u ≠ 0) (_ : Real.sinh v ≠ 0) (h : RealFunctions.coth u = RealFunctions.coth v) : |u| = |v| :=
  congrArg _ (Real.tanh_injective (inv_injective (by simpa only [RealFunctions.coth, one_div] using h)))
theorem abs_eq_of_csch_eq (u v : ℝ) (_ : Real.sinh u ≠ 0) (_ : Real.sinh v ≠ 0) (h : RealFunctions.csch u = RealFunctions.csch v) : |u| = |v| :=
  congrArg _ (Real.sinh_injective (inv_injective (by simpa only [RealFunctions.csch, one_div] using h)))

end OSR.Toolkit
