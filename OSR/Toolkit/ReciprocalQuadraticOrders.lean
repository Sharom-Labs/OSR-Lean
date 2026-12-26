module

public import OSR.HeadSemantics
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReciprocalSubstitution

/-! # Quadratic powers under reciprocal substitution without order tests. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.FractionalPower

/-- The reciprocal quadratic differs by a positive square over the reals.
Use powers of the square rather than powers of the possibly negative variable. -/
theorem reciprocal_quadratic_orders_real (E : HeadInterpretation ℝ) {d e t p : ℝ} (ht : t ≠ 0)
    (h : (PowerExtension.realWithHeads E).powDefined (d + e * t ^ 2) p) :
    let P := PowerExtension.realWithHeads E
    P.powDefined (e + d * t⁻¹ ^ 2) p ∧ P.powDefined (t⁻¹ ^ 2) (-(p + 1)) ∧
      P.pow (d + e * t ^ 2) p =
        P.pow (e + d * t⁻¹ ^ 2) p * P.pow (t⁻¹ ^ 2) (-(p + 1)) * (t ^ 2)⁻¹ := by
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  have hs : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have he : d + e * t ^ 2 = t ^ 2 * (e + d * t⁻¹ ^ 2) := by
    field_simp
    ring
  have dE := pow_defined_scale_real (E := E) (t ^ 2)⁻¹ (d + e * t ^ 2) p (inv_pos.2 hs) h
  rw [he, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at dE
  have ep := (L.alg.mul_base _ _ _ (.inr hs) (he ▸ h) dE).2
  obtain ⟨dy, ey⟩ := PowersOfReciprocalsLaw.realWithHeads E _ (p + 1) (.inl hs)
  rw [← inv_pow] at dy ey
  have shift := L.pow.pow_add_int (t ^ 2) p 1 hs.ne'
  rw [Int.cast_one, zpow_one] at shift
  exact ⟨dE, dy, by rw [he, ep, ey, shift]; field_simp⟩

/-- Over the complex numbers the quadratic remains under a single power; this
avoids creating a cut in its factors that the source does not have. -/
theorem reciprocal_quadratic_unsplit {K : Type} [Field K] {I : FieldInterpretation K}
    {P : PowerExtension I} {d e t p : K} (ht : t ≠ 0)
    (h : P.powDefined (d + e * t ^ 2) p) :
    P.powDefined ((e + d * t⁻¹ ^ 2) * (t⁻¹ ^ 2)⁻¹) p ∧
      P.pow ((e + d * t⁻¹ ^ 2) * (t⁻¹ ^ 2)⁻¹) p = P.pow (d + e * t ^ 2) p := by
  have hEq : (e + d * t⁻¹ ^ 2) * (t⁻¹ ^ 2)⁻¹ = d + e * t ^ 2 := by
    rw [← inv_pow, inv_inv]
    field_simp
    ring
  rw [hEq]
  exact ⟨h, rfl⟩

end OSR.Toolkit
