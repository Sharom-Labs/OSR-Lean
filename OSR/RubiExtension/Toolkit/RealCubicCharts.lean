module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Real charts for a split cubic

`a < b < c` are the ordered roots. Use an affine map on the bounded positive
interval, and a reciprocal affine map on the unbounded one. Reflection
exchanges the positive-leading and negative-leading cases.
-/
namespace OSR.RubiExtension.Toolkit

/-- Bounded interval of a positive-leading split cubic. The factor multiplying
`u(1-u)(1-ku)` is for the differential, not for the untransformed equation. -/
theorem real_cubic_chart_bounded {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : a < x ∧ x < b) :
    let u := (x-a)/(b-a)
    let k := (b-a)/(c-a)
    0 < u ∧ u < 1 ∧ k < 1 ∧
      (b-a)⁻¹ ^ 2 * ((x-a)*(x-b)*(x-c)) = (c-a)*u*(1-u)*(1-k*u) := by
  dsimp
  have hb := sub_pos.mpr hab
  have hc : 0 < c-a := sub_pos.mpr (hab.trans hbc)
  refine ⟨div_pos (sub_pos.mpr hx.1) hb, (div_lt_one hb).mpr (by linarith [hx.2]),
    (div_lt_one hc).mpr (by linarith), ?_⟩
  field_simp [hb.ne', hc.ne']
  ring

/-- Unbounded interval of a positive-leading split cubic. It maps the finite
endpoint and infinity to 0 and 1 and keeps the parameter below 1. -/
theorem real_cubic_chart_unbounded {a b c x : ℝ} (hab : a < b) (hbc : b < c) (hx : c < x) :
    let u := (x-c)/(x-b)
    let k := (b-a)/(c-a)
    let d := (c-b)/(x-b)^2
    0 < u ∧ u < 1 ∧ k < 1 ∧
      HasDerivAt (fun y => (y-c)/(y-b)) d x ∧
      d ^ 2 * ((x-a)*(x-b)*(x-c)) = (c-a)*u*(1-u)*(1-k*u) := by
  dsimp
  have hb : 0 < x-b := sub_pos.mpr (hbc.trans hx)
  have hc : 0 < c-a := sub_pos.mpr (hab.trans hbc)
  refine ⟨div_pos (sub_pos.mpr hx) hb, (div_lt_one hb).mpr (by linarith),
    (div_lt_one hc).mpr (by linarith), ?_, ?_⟩
  · refine (((hasDerivAt_id x).sub_const c).fun_div ((hasDerivAt_id x).sub_const b) hb.ne').congr_deriv ?_
    simp only [id_eq, one_mul, mul_one]
    ring
  · field_simp [hb.ne', hc.ne']
    ring

/-- Negating the variable reverses both root order and leading sign. -/
theorem real_cubic_reflect (a b c x : ℝ) :
    -((x-a)*(x-b)*(x-c)) = (-x-(-c))*(-x-(-b))*(-x-(-a)) := by ring

/-- A nonzero real sheet of the positive-leading cubic lies in exactly one
of the two available intervals. This uses the polynomial sign, not a sign
convention on the radical inherited from the substitution. -/
theorem real_cubic_positive_components {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (hx : 0 < (x-a)*(x-b)*(x-c)) : (a < x ∧ x < b) ∨ c < x := by
  by_cases ha : a < x
  · by_cases hb : x < b
    · exact Or.inl ⟨ha, hb⟩
    · have h₁ : 0 ≤ (x-a)*(x-b) := mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr (le_of_not_gt hb))
      refine Or.inr (sub_pos.mp ?_)
      by_contra! hc
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h₁ hc)) hx
  · have h₁ : 0 ≤ (x-a)*(x-b) := mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (le_of_not_gt ha)) (sub_nonpos.mpr ((le_of_not_gt ha).trans hab.le))
    have h₂ := sub_nonpos.mpr ((le_of_not_gt ha).trans (hab.trans hbc).le)
    exact False.elim ((not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h₁ h₂)) hx)

/-- All four split-cubic sign components have a real chart. The reflected
charts reverse the derivative but not its square. -/
theorem real_split_cubic_chart {a b c x q : ℝ} (hab : a < b) (hbc : b < c)
    (hx : 0 < q*((x-a)*(x-b)*(x-c))) :
    ∃ (U : ℝ → ℝ) (k d A : ℝ), 0 < U x ∧ U x < 1 ∧ k < 1 ∧ 0 < A ∧
      HasDerivAt U d x ∧ d^2*(q*((x-a)*(x-b)*(x-c))) = A*(U x)*(1-U x)*(1-k*U x) := by
  have affine {p r : ℝ} (t : ℝ) :
      HasDerivAt (fun y => (y-r)/(p-r)) (p-r)⁻¹ t := by
    simpa using ((hasDerivAt_id t).sub_const r).div_const (p-r)
  have pos {a b c x q : ℝ} (hab : a < b) (hbc : b < c) (hq : 0 < q)
      (hx : 0 < q*((x-a)*(x-b)*(x-c))) :
      ∃ (U : ℝ → ℝ) (k d A : ℝ), 0 < U x ∧ U x < 1 ∧ k < 1 ∧ 0 < A ∧
        HasDerivAt U d x ∧ d^2*(q*((x-a)*(x-b)*(x-c))) = A*(U x)*(1-U x)*(1-k*U x) := by
    have hProd : 0 < (x-a)*(x-b)*(x-c) := pos_of_mul_pos_right hx hq.le
    have hA : 0 < q*(c-a) := mul_pos hq (sub_pos.mpr (hab.trans hbc))
    rcases real_cubic_positive_components hab hbc hProd with h | h
    · obtain ⟨hu₀, hu₁, hk, he⟩ := real_cubic_chart_bounded hab hbc h
      refine ⟨_, _, _, _, hu₀, hu₁, hk, hA, affine (p := b) (r := a) x, ?_⟩
      linear_combination q*he
    · obtain ⟨hu₀, hu₁, hk, hdu, he⟩ := real_cubic_chart_unbounded hab hbc h
      refine ⟨_, _, _, _, hu₀, hu₁, hk, hA, hdu, ?_⟩
      linear_combination q*he
  by_cases hq : 0 < q
  · exact pos hab hbc hq hx
  · have hq' : q < 0 := lt_of_le_of_ne (le_of_not_gt hq) (left_ne_zero_of_mul hx.ne')
    have he : q*((x-a)*(x-b)*(x-c)) = (-q)*((-x-(-c))*(-x-(-b))*(-x-(-a))) := by
      rw [← real_cubic_reflect]
      ring
    obtain ⟨U, k, d, A, hu₀, hu₁, hk, hA, hdu, hY⟩ :=
      pos (neg_lt_neg hbc) (neg_lt_neg hab) (neg_pos.mpr hq') (he ▸ hx)
    refine ⟨fun v => U (-v), k, -d, A, hu₀, hu₁, hk, hA, ?_, ?_⟩
    · simpa [Function.comp_def] using hdu.comp x (hasDerivAt_id x).neg
    · rw [he, neg_sq]
      exact hY

end OSR.RubiExtension.Toolkit
