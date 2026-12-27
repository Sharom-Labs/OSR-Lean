module

public import OSR.FractionalPower.Semantics

/-! # Combining equal powers of complementary affine factors -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Multiply real powered bases on their shared defined domain. -/
theorem real_pow_mul_of_defined {u v p : ℝ}
    (hu : PowerExtension.real.powDefined u p) (hv : PowerExtension.real.powDefined v p) :
    PowerExtension.real.powDefined (u * v) p ∧
      PowerExtension.real.pow (u * v) p =
        PowerExtension.real.pow u p * PowerExtension.real.pow v p := by
  change (0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)) at hu
  change (0 < v ∨ (v ≠ 0 ∧ ∃ k : ℤ, p = k)) at hv
  change (0 < u * v ∨ (u * v ≠ 0 ∧ ∃ k : ℤ, p = k)) ∧
    Real.rpow (u * v) p = Real.rpow u p * Real.rpow v p
  have hu0 := hu.elim ne_of_gt And.left
  have hv0 := hv.elim ne_of_gt And.left
  by_cases h : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := h
    refine ⟨Or.inr ⟨mul_ne_zero hu0 hv0, k, rfl⟩, ?_⟩
    change (u * v) ^ (k : ℝ) = u ^ (k : ℝ) * v ^ (k : ℝ)
    simp only [Real.rpow_intCast, mul_zpow]
  · have hu' := hu.resolve_right fun H => h H.2
    have hv' := hv.resolve_right fun H => h H.2
    exact ⟨Or.inl (mul_pos hu' hv'), Real.mul_rpow hu'.le hv'.le⟩

end OSR.Rubi
