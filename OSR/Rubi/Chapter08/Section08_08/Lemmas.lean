module

public import OSR.Heads.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! # Section 8.8: `ln(1 - z)` in rules with polylogarithms -/

namespace OSR.Rubi.Section08_08

open OSR OSR.Calculus OSR.FractionalPower

theorem hasDerivAt_ln_at_one_sub_real (E : HeadInterpretation ℝ) : ∀ z ∈ {x : ℝ | x < 1},
    (FieldInterpretation.real.withHeadInterpretation E).lnDefined (1 - z) ∧
      HasDerivAt (FieldInterpretation.real.withHeadInterpretation E).ln (1 - z)⁻¹ (1 - z) := fun z hz => by
  have h : 0 < 1 - z := sub_pos.2 hz
  exact ⟨h, Real.hasDerivAt_log h.ne'⟩

theorem hasDerivAt_ln_at_one_sub_complex (E : HeadInterpretation ℂ) : ∀ z ∈ Heads.polyLogPlane,
    (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (1 - z) ∧
      HasDerivAt (FieldInterpretation.complex.withHeadInterpretation E).ln (1 - z)⁻¹ (1 - z) := fun z hz => by
  have h : 1 - z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases hz with hz | hz
    · exact .inr (by simpa using hz)
    · exact .inl (by simpa using hz)
  exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩

end OSR.Rubi.Section08_08
