module

public import OSR.RubiExtension.Chapter01.Section01_02_02_07.ReciprocalWeight
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.CubicNormalization

@[expose] public section

/-! # Match the weighted reciprocal cubic to the real conjugate-pair chart

The existing normalization uses `e/D`; the weighted transfer uses `1/D`.
The cubic heights, center, and leading coefficient rescale by `e`.
-/
namespace OSR.RubiExtension.QuarticQuotients

open OSR.RubiExtension.Trinomials

noncomputable section

/-- A genuine real conjugate pair gives the required nonzero chart
parameters, with no root separation in the real coefficient field. -/
theorem normalize_real_conjugate {a b c d e : ℝ} (hc : 0 < c)
    (hΔ : b ^ 2 < 4*a*c) (hd : d ≠ 0) (he : e ≠ 0) :
    let τ := CubicNormalization.anchor d e
    let q := -d * CubicNormalization.quad a b c τ / e
    let r := 1/d
    let α := CubicNormalization.center a b c τ / e
    let β := CubicNormalization.height a b c τ / e
    q ≠ 0 ∧ r ≠ 0 ∧ β ≠ 0 ∧ ∀ u, cubic a b c d e u = CubicChart.cubic q r α β u := by
  intro τ q r α β
  refine ⟨div_ne_zero (mul_ne_zero (neg_ne_zero.2 hd) (CubicNormalization.quad_pos hc hΔ τ).ne') he,
    one_div_ne_zero hd, div_ne_zero (CubicNormalization.height_pos hc hΔ).ne' he, ?_⟩
  intro u
  let q₀ := -d * CubicNormalization.quad a b c τ
  let r₀ := e / d
  let α₀ := CubicNormalization.center a b c τ
  let β₀ := CubicNormalization.height a b c τ
  have h₁ : cubic a b c d e u * e ^ 4 = CubicChart.cubic q₀ r₀ α₀ β₀ (e*u) := by
    rw [show CubicChart.cubic q₀ r₀ α₀ β₀ (e*u) = _ from
      CubicNormalization.reciprocal_cubic hc hΔ hd he (e*u)]
    unfold cubic CubicNormalization.anchor CubicNormalization.quad
    field_simp
    ring
  have h₂ : CubicChart.cubic q₀ r₀ α₀ β₀ (e*u) = CubicChart.cubic q r α β u * e ^ 4 := by
    unfold q r α β r₀ q₀ α₀ β₀ CubicChart.cubic
    field_simp
  exact mul_right_cancel₀ (pow_ne_zero 4 he) (h₁.trans h₂)

end
end OSR.RubiExtension.QuarticQuotients
