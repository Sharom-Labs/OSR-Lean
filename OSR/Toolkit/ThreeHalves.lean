module

public import OSR.FractionalPower.Semantics -- shake: keep (Lean needs it here; no declaration says why)

@[expose] public section

/-! # Three halves is not an integer. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem three_half_ne_int {K : Type} [Field K] [CharZero K] (n : ℤ) : (3 * 2⁻¹ : K) ≠ n := by
  intro h
  have h1 : (3 : K) = ((2 * n : ℤ) : K) := by push_cast; rw [← h]; field_simp
  have h2 : (3 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

end OSR.Toolkit
