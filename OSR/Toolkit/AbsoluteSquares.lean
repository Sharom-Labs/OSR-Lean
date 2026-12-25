module

public import OSR.HeadSemantics
import OSR.Toolkit.AbsoluteFactors

@[expose] public section

/-! # A power of a square over ℝ, with an absolute value -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- If `k Q = S^2`, then `Q^p` is a constant times `|S|^(2 p)`, for every exponent `p` for which
`Q^p` has a value. -/
theorem pow_eq_mul_abs_pow_of_mul_eq_sq (E : HeadInterpretation ℝ) {k p Q S : ℝ} (k0 : k ≠ 0) (h : k * Q = S ^ 2)
    (hd : (PowerExtension.realWithHeads E).powDefined Q p) :
    (PowerExtension.realWithHeads E).powDefined |S| (2 * p) ∧ (PowerExtension.realWithHeads E).pow |S| (2 * p) ≠ 0 ∧
      (PowerExtension.realWithHeads E).pow Q p * ((PowerExtension.realWithHeads E).pow |S| (2 * p))⁻¹ = k⁻¹ ^ p ∧
        k⁻¹ ^ p * (PowerExtension.realWithHeads E).pow |S| (2 * p) = (PowerExtension.realWithHeads E).pow Q p := by
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hd ⊢
  have hQ : Q ≠ 0 := by rcases hd with h | h; exacts [h.ne', h.1]
  have hS : S ≠ 0 := by rintro rfl; simp [k0, hQ] at h
  have hA : 0 < |S| := abs_pos.2 hS
  have hB : |S| ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have hs : |S| ^ (2 * p) = (S ^ 2) ^ p := by
    rw [Real.rpow_mul hA.le, ← sq_abs S]; norm_cast
  have he : Q = k⁻¹ * S ^ 2 := by rw [← h, inv_mul_cancel_left₀ k0]
  have key : k⁻¹ ^ p * |S| ^ (2 * p) = Q ^ p := by
    rw [hs, he]
    rcases hd with hd | ⟨-, j, rfl⟩
    · have hk : 0 < k⁻¹ := by
        rw [he] at hd; exact (pos_iff_pos_of_mul_pos hd).2 (by positivity)
      rw [Real.mul_rpow hk.le (sq_nonneg _)]
    · simp only [Real.rpow_intCast, mul_zpow]
  exact ⟨.inl hA, hB, by rw [← key, mul_inv_cancel_right₀ hB], key⟩

end OSR.Toolkit
