module

public import OSR.RubiExtension.Toolkit.AlgebraicCharts
public import OSR.RubiExtension.Toolkit.RealCubicCharts
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Moving a split quartic branch to infinity

A finite source point with nonzero radical is in the reciprocal chart at any
of the four roots. No choice involving an exponent or an asymptotic power is
needed. The leading coefficient of the resulting cubic is the derivative of
the original quartic at the moved branch.
-/
namespace OSR.RubiExtension.Toolkit

variable {K : Type*} [Field K]

/-- The identity is written with the original point as input so that there is
no denominator at the new point other than the chart denominator itself. -/
theorem split_quartic_reciprocal {q a b c s x : K} (hx : x ≠ s)
    (ha : a ≠ s) (hb : b ≠ s) (hc : c ≠ s) :
    let v := (x-s)⁻¹
    v^4 * (q*((x-s)*(x-a)*(x-b)*(x-c))) =
      (q*(s-a)*(s-b)*(s-c))*((v-(a-s)⁻¹)*(v-(b-s)⁻¹)*(v-(c-s)⁻¹)) := by
  have h (r : K) (hr : r ≠ s) : (x-s)⁻¹ * (x-r) = (s-r)*((x-s)⁻¹-(r-s)⁻¹) := by
    field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hr]
    ring
  dsimp
  calc
    _ = q*((x-s)⁻¹*(x-a))*((x-s)⁻¹*(x-b))*((x-s)⁻¹*(x-c)) := by
      calc
        _ = ((x-s)⁻¹*(x-s)) * (q*((x-s)⁻¹*(x-a))*((x-s)⁻¹*(x-b))*((x-s)⁻¹*(x-c))) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hx), one_mul]
    _ = _ := by rw [h a ha, h b hb, h c hc]; ring

/-- The remaining three reciprocal branch coordinates are distinct. -/
theorem split_quartic_reciprocal_distinct {a b s : K} (hab : a ≠ b) :
    (a-s)⁻¹ ≠ (b-s)⁻¹ := fun h => hab (sub_left_inj.mp (inv_injective h))

/-- In the real chart obtained by moving the smallest branch to infinity,
the remaining roots are already ordered in reverse order. -/
theorem real_split_quartic_chart {q s a b c x : ℝ} (hsa : s < a) (hab : a < b) (hbc : b < c)
    (hx : 0 < q*((x-s)*(x-a)*(x-b)*(x-c))) :
    ∃ (U : ℝ → ℝ) (k d A : ℝ), 0 < U x ∧ U x < 1 ∧ k < 1 ∧ 0 < A ∧
      HasDerivAt U d x ∧ d^2*(q*((x-s)*(x-a)*(x-b)*(x-c))) = A*(U x)*(1-U x)*(1-k*U x) := by
  let v (t : ℝ) := (t-s)⁻¹
  let Q (t : ℝ) := (q*(s-a)*(s-b)*(s-c))*((t-(c-s)⁻¹)*(t-(b-s)⁻¹)*(t-(a-s)⁻¹))
  have hx₀ : x ≠ s := by rintro rfl; simp at hx
  have hva : (b-s)⁻¹ < (a-s)⁻¹ := (inv_lt_inv₀ (sub_pos.mpr (hsa.trans hab)) (sub_pos.mpr hsa)).mpr (sub_lt_sub_right hab s)
  have hvb : (c-s)⁻¹ < (b-s)⁻¹ :=
    (inv_lt_inv₀ (sub_pos.mpr ((hsa.trans hab).trans hbc)) (sub_pos.mpr (hsa.trans hab))).mpr (sub_lt_sub_right hbc s)
  have he : v x^4*(q*((x-s)*(x-a)*(x-b)*(x-c))) = Q (v x) := by
    convert split_quartic_reciprocal (q := q) hx₀ hsa.ne' (hsa.trans hab).ne' ((hsa.trans hab).trans hbc).ne' using 1
    dsimp [Q, v]
    ring
  have hvpow : 0 < (v x)^4 := by
    rw [show (v x)^4 = ((v x)^2)^2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero _ (inv_ne_zero (sub_ne_zero.mpr hx₀)))
  have hvpos : 0 < Q (v x) := he ▸ mul_pos hvpow hx
  obtain ⟨U, k, d, A, hu₀, hu₁, hk, hA, hd, hU⟩ := real_split_cubic_chart hvb hva hvpos
  have hv' : HasDerivAt v (-(v x)^2) x := by
    convert (hasDerivAt_fractional_linear (a := 0) (b := 1) (c := 1) (d := -s) (x := x)
      (by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hx₀)) using 1
    · funext t
      simp [v, sub_eq_add_neg, one_div]
    · simp [v, sub_eq_add_neg, div_eq_mul_inv, inv_pow]
  refine ⟨fun t => U (v t), k, d * (-(v x)^2), A, hu₀, hu₁, hk, hA, HasDerivAt.comp x hd hv', ?_⟩
  change _ = A*(U (v x))*(1-U (v x))*(1-k*U (v x))
  change d^2 * Q (v x) = _ at hU
  rw [← hU, ← he]
  ring

end OSR.RubiExtension.Toolkit
