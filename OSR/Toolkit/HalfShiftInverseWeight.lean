module

public import OSR.Toolkit.ReductionScale

/-! # Half-power shifts of the weight in inverse-function integration by parts. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The negative half-power witnesses that positive scaling preserves root definedness. -/
theorem rootDefined_of_positive_scale (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    {d u v : 𝕜} (hd : I.lt 0 d) (hu : I.rootDefined u 2) (hu0 : u ≠ 0) (hv : v = d * u) :
    I.rootDefined v 2 := by
  subst v
  exact L.root_of_half _ (-2⁻¹) 0
    (S.scale _ _ _ (.inr hd) (L.root_of_pos _ hd).2 (L.root_pow _ _ hu hu0)) (by simp)

/-- A nonzero radicand with a square root allows either half shift of any defined power. -/
theorem half_shift_inverse_weight [CharZero 𝕜] (L : InterpretationLaws I P) {u p : 𝕜}
    (h : P.powDefined u p) (hr : I.rootDefined u 2) :
    (P.powDefined u (p + 1 * 2⁻¹) ∧ P.pow u (p + 1 * 2⁻¹) = P.pow u p * I.root u 2) ∧
    (P.powDefined u (p + -1 * 1 * 2⁻¹) ∧ P.pow u (p + -1 * 1 * 2⁻¹) = P.pow u p * (I.root u 2)⁻¹) ∧
    P.pow u (p + 1 * 2⁻¹ + -1) = P.pow u p * (I.root u 2)⁻¹ := by
  have h0 := L.pow.ne_zero _ _ h
  have hHalf := L.root_pow u (2⁻¹) hr h0
  have hNeg := L.shift (-1) 0 hHalf rfl (e := -1 * 1 * 2⁻¹) (by push_cast; ring) rfl
  obtain ⟨h1, e1⟩ := L.alg.add u p (1 * 2⁻¹) h (by simpa using hHalf)
  obtain ⟨h2, e2⟩ := L.alg.add u p (-1 * 1 * 2⁻¹) h hNeg.1
  have he : p + 1 * 2⁻¹ + -1 = p + -1 * 1 * 2⁻¹ := by field_simp; ring
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ?_⟩
  · rw [e1, one_mul, L.pow_half u h0]
  · rw [e2, hNeg.2, zpow_neg_one, zpow_zero, mul_one, L.pow_half u h0]
  · rw [he, e2, hNeg.2, zpow_neg_one, zpow_zero, mul_one, L.pow_half u h0]

end OSR.Toolkit
