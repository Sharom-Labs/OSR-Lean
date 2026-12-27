module

public import OSR.Toolkit.ReductionScale

@[expose] public section

/-! # Scaling an affine power, including a constant base -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Factor the written affine power by the substitution slope, or use the exact identity
at the constant base when the general scaling law does not apply. -/
theorem scale_affine_power (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (S : PositiveScaleLaws I P) {a b c d m t : 𝕜} (hb : b ≠ 0)
    (hd : ((∃ k : ℤ, m = k) ∨ I.lt 0 b) ∨ d = 0)
    (hfactor : ((∃ k : ℤ, m = k) ∨ I.lt 0 b) ∨
      (P.powDefined (b * c) m ∧ (P.powDefined b m ∧ P.powDefined c m) ∧
        P.pow (b * c) m = P.pow b m * P.pow c m))
    (hs : P.powDefined (c + d * t) m) :
    P.powDefined (b * c + -(a * d) + d * (a + b * t)) m ∧
    P.powDefined b (m + 1) ∧ P.pow b (m + 1) ≠ 0 ∧
    (P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b) =
      P.pow (c + d * t) m := by
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have hf : P.powDefined (b * (c + d * t)) m ∧ P.powDefined b m ∧
      P.pow (b * (c + d * t)) m = P.pow b m * P.pow (c + d * t) m := by
    by_cases hscale : (∃ k : ℤ, m = k) ∨ I.lt 0 b
    · have h := S.scale b (c + d * t) m hscale hb hs
      exact ⟨h, A.mul_base b (c + d * t) m hscale h hs⟩
    · obtain rfl := hd.resolve_left hscale
      obtain ⟨hbc, ⟨hb₀, _⟩, heq⟩ := hfactor.resolve_left hscale
      simpa using And.intro hbc (And.intro hb₀ heq)
  obtain ⟨h, hb₀, hsplit⟩ := hf
  have hb₁ := K.defined_of_eq_add_int 1 hb₀ (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  refine ⟨e ▸ h, hb₁, A.ne_zero _ _ hb₁, ?_⟩
  rw [e, hsplit, K.pow_add_one _ hb]
  have hn := A.ne_zero _ _ hb₀
  field_simp

end OSR.Toolkit
