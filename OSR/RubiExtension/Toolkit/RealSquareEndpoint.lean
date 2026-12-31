module

public import OSR.RubiExtension.Toolkit.RealSplitCubicIntegral
public import OSR.RubiExtension.Toolkit.RealPrimitiveGluing
import OSR.RubiExtension.Toolkit.SquareNormalization
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Real primitives at the endpoint of a square chart -/

namespace OSR.RubiExtension.Toolkit

open Filter Set
open scoped Topology BigOperators

/-- The two punctured sides of the square map both approach zero from the right. -/
theorem real_square_tendsto_right_zero {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (hne : ∀ᶠ x in l, x ≠ 0) : Tendsto (fun x : ℝ => x^2) l (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : ContinuousAt (fun x : ℝ => x^2) 0 := continuousAt_id.pow 2
    simpa only [zero_pow two_ne_zero] using h.tendsto.mono_left hl
  · exact hne.mono fun x hx => sq_pos_of_ne_zero hx

/-- A fixed right-hand primitive in `t` yields opposite primitives in `x`
where `t=x²`. After matching their constants they differentiate at zero
whenever the original coefficient is continuous. -/
theorem real_square_endpoint {F y R : ℝ → ℝ} (j : ℤ)
    (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt F (t^j*R t/(Real.sqrt t*y t)) t)
    (hY : ∀ᶠ t in 𝓝[>] (0 : ℝ), y t ≠ 0)
    (hc : ContinuousAt (fun x : ℝ => x^(2*j)*R (x^2)/y (x^2)) 0) :
    let G (x : ℝ) := (2 : ℝ)⁻¹ * F (x^2)
    ∃ L R₀ : ℝ, ∀ᶠ x in 𝓝 (0 : ℝ),
      HasDerivAt (fun t => if t < 0 then -G t - L else if 0 < t then G t - R₀ else 0)
        (x^(2*j)*R (x^2)/y (x^2)) x := by
  intro G
  have hl : ∀ᶠ x in 𝓝[<] (0 : ℝ), x < 0 := self_mem_nhdsWithin
  have hr : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have sl := real_square_tendsto_right_zero nhdsWithin_le_nhds (hl.mono fun _ h => h.ne)
  have sr := real_square_tendsto_right_zero nhdsWithin_le_nhds (hr.mono fun _ h => h.ne')
  have dl : ∀ᶠ x in 𝓝[<] (0 : ℝ), HasDerivAt (fun x => -G x) (x^(2*j)*R (x^2)/y (x^2)) x := by
    filter_upwards [sl.eventually hF, sl.eventually hY, hl] with x h hy hx
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hx, neg_mul, ← mul_neg] at h
    have hd := (square_pullback_even j hx.ne (neg_ne_zero.mpr hy) h).fun_neg
    simpa only [G, div_neg, neg_neg] using hd
  have dr : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt G (x^(2*j)*R (x^2)/y (x^2)) x := by
    filter_upwards [sr.eventually hF, sr.eventually hY, hr] with x h hy hx
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hx] at h
    exact square_pullback_even j hx.ne' hy h
  obtain ⟨L,R₀,_,_,h⟩ := RealPrimitiveGluing.exists_hasDerivAt_join dl dr hc
  refine ⟨L,R₀,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp dl, eventually_nhdsWithin_iff.mp dr] with x hL hR
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply ((hL hx).sub_const L).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact ite_eq_left (show t < 0 from ht)
  · exact h
  · apply ((hR hx).sub_const R₀).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (ite_eq_right (not_lt_of_ge (le_of_lt ht))).trans (ite_eq_left ht)

/-- Near a right-hand endpoint all regular points fall on the same side of
any fixed middle root. Even when the endpoint is that root, a single
anchor can be chosen for the entire sufficiently small punctured interval. -/
theorem real_split_cubic_hermite_right_germ {ι : Type*} {s : Finset ι} {ρ : ι → ℝ}
    {a b c q z : ℝ} {Y : ℝ → ℝ} (hab : a < b) (hbc : b < c)
    (hY : ∀ᶠ t in 𝓝[>] z, 0 < Y t ∧ Y t ^ 2 = q*((t-a)*(t-b)*(t-c)) ∧
      HasDerivAt Y (q*((t-b)*(t-c)+(t-a)*(t-c)+(t-a)*(t-b))/(2*Y t)) t ∧
      ∀ i ∈ s, t ≠ ρ i)
    (hρ : Set.Pairwise ↑s fun i j => ρ i ≠ ρ j) (n : ι → ℕ) (N : Polynomial ℝ) :
    ∃ (w : ℝ) (D : ℝ → ℝ) (A B : ℝ) (C : ι → ℝ), z < w ∧
      let poles := s.filter fun i => ρ i ≠ a ∧ ρ i ≠ b ∧ ρ i ≠ c
      ∀ᶠ t in 𝓝[>] z,
        HasDerivAt (fun v => D v*Y v + realSplitCubicPrimitive poles ρ C a b c q w (Y w) A B v)
          ((N.eval t / ∏ i ∈ s, (t-ρ i)^n i) / Y t) t := by
  have hside : ∀ᶠ t in 𝓝[>] z, (t < b ↔ z < b) ∧ (b < t ↔ b ≤ z) := by
    by_cases hb : z < b
    · have ht : ∀ᶠ t in 𝓝 z, t < b := Iio_mem_nhds hb
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with t ht
      exact ⟨iff_of_true ht hb, iff_of_false (not_lt_of_ge ht.le) (not_le_of_gt hb)⟩
    · have h : b ≤ z := le_of_not_gt hb
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hbt : b < t := h.trans_lt ht
      exact ⟨iff_of_false hbt.not_gt hb, iff_of_true hbt h⟩
  have hz : ∀ᶠ t in 𝓝[>] z, z < t := self_mem_nhdsWithin
  obtain ⟨w, hw, hW, hsidew⟩ := (hz.and (hY.and hside)).exists
  obtain ⟨D,A,B,C,h⟩ := real_split_cubic_hermite_fixed_anchor hab hbc hW.1.ne' hW.2.1 hρ n N
  refine ⟨w,D,A,B,C,hw,?_⟩
  filter_upwards [hY,hside] with t ht htS
  exact (h ht.1.ne' ht.2.1 ht.2.2.1 ht.2.2.2
    ⟨htS.1.trans hsidew.1.symm, htS.2.trans hsidew.2.symm⟩ (iff_of_true ht.1 hW.1)).2

end OSR.RubiExtension.Toolkit
