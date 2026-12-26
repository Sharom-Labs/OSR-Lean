module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Reciprocal substitution at integral orders -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- At integral order reflection of the exponent compensates inversion even on the negative axis. -/
theorem InterpretationLaws.pow_reciprocal_neg_of_int (L : InterpretationLaws I P)
    {x n q : 𝕜} (hx : x ≠ 0) (hn : ∃ j : ℤ, n = j) (hq : q = -n) :
    P.powDefined x⁻¹ q ∧ P.pow x⁻¹ q = P.pow x n := by
  obtain ⟨j, rfl⟩ := hn
  have he : q = ((-j : ℤ) : 𝕜) := by push_cast; exact hq
  rw [he, L.pow.pow_int, L.pow.pow_int]
  exact ⟨L.pow.int_defined _ _ (inv_ne_zero hx), by simp [zpow_neg, inv_zpow]⟩

/-- The factor in the scaled reciprocal substitution is constant across the cut at integral order. -/
theorem InterpretationLaws.eventually_scaled_pow_reciprocal_of_int (L : InterpretationLaws I P)
    {e m t : 𝕜} (hm : ∃ j : ℤ, m = j)
    (h : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) m) :
    ∃ ω : 𝕜, ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ P.powDefined x⁻¹ m ∧
      P.pow (e * x) m = ω * (P.pow x⁻¹ m)⁻¹ := by
  obtain ⟨j, rfl⟩ := hm
  refine ⟨e ^ j, h.mono fun x hx => ?_⟩
  have x0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  exact ⟨x0, L.pow.int_defined _ _ (inv_ne_zero x0), by simp [L.pow.pow_int, mul_zpow, inv_zpow]⟩

end OSR.Toolkit
