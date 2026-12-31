module

public import OSR.Toolkit.Hypergeometric2F1

@[expose] public section

namespace OSR.RubiExtension.Exponentials

open OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Exact simultaneous parameter-pole locus for the two opposite exponential
coordinates. `m` is the total order; `γ` is the scaled weight slope. -/
theorem opposite_parameters_both_poles {m γ : 𝕜} :
    IsNonpositiveInteger (-m / 2 - γ) ∧ IsNonpositiveInteger (-m / 2 + γ) ↔
      ∃ j k : ℕ, m = (j : 𝕜) + k ∧ 2 * γ = (j : 𝕜) - k := by
  constructor
  · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩⟩
    refine ⟨j, k, ?_, ?_⟩
    · linear_combination -hj - hk
    · linear_combination hk - hj
  · rintro ⟨j, k, hm, hγ⟩
    constructor
    · refine ⟨j, ?_⟩
      linear_combination -hm / 2 - hγ / 2
    · refine ⟨k, ?_⟩
      linear_combination -hm / 2 + hγ / 2

/-- Away from the simultaneous pole locus the first admissible orientation
is available at the parameter level. This makes no assertion about cuts of
its written factors or arguments. -/
theorem opposite_parameters_available {m γ : 𝕜}
    (h : ∀ j k : ℕ, m = (j : 𝕜) + k → 2 * γ ≠ (j : 𝕜) - k) :
    ¬IsNonpositiveInteger (-m / 2 - γ) ∨ ¬IsNonpositiveInteger (-m / 2 + γ) := by
  by_cases h₁ : IsNonpositiveInteger (-m / 2 - γ)
  · refine .inr fun h₂ => ?_
    obtain ⟨j, k, hm, hγ⟩ := opposite_parameters_both_poles.mp ⟨h₁, h₂⟩
    exact h j k hm hγ
  · exact .inl h₁

end OSR.RubiExtension.Exponentials
