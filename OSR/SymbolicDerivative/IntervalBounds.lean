module

public import OSR.Core.Calculus -- shake: keep (Lean needs it here; no declaration says why)
public import OSR.Interp -- shake: keep (Lean needs it here; no declaration says why)

@[expose] public section

/-! # Strict bounds from a neighborhood. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable {I : FieldInterpretation 𝕜}

/-! ## Strict bounds from a neighbourhood -/

/-- An argument `c * v` with `c ≠ 0` that stays in `[-1, 1]` for `v` near `t` is strictly inside
at `t` (multiplication by `c` is a homeomorphism): the strict bound under which `arcsin` and
`arccos` are differentiable. -/
theorem mem_Ioo_of_eventually_mul {c t : ℝ} (hc : c ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, -1 ≤ c * v ∧ c * v ≤ 1) : -1 < c * t ∧ c * t < 1 := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ c hc
  have hs : e ⁻¹' Set.Icc (-1) 1 ∈ 𝓝 t := by
    filter_upwards [h] with v hv
    exact hv
  have ht : t ∈ interior (e ⁻¹' Set.Icc (-1) 1) := mem_interior_iff_mem_nhds.2 hs
  rw [← e.preimage_interior, interior_Icc] at ht
  exact ht

end OSR.SymbolicDerivative
