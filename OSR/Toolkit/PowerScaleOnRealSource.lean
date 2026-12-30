module

public import OSR.HeadSemantics

@[expose] public section

/-! The real power domain of a scaled, nonnegative base. -/

namespace OSR.Toolkit

open OSR OSR.FractionalPower

/-- A real power of `d*v` with `v ≥ 0` either has integer exponent or forces a positive constant scale. -/
theorem integer_power_or_scale_pos_of_defined (E : HeadInterpretation ℝ) {d v p : ℝ}
    (hv : 0 ≤ v) (h : (PowerExtension.realWithHeads E).powDefined (d * v) p) :
    (∃ k : ℤ, p = k) ∨ 0 < d := by
  rcases h with h | ⟨_, k, hk⟩
  · exact .inr (pos_of_mul_pos_left h hv)
  · exact .inl ⟨k, hk⟩

end OSR.Toolkit
