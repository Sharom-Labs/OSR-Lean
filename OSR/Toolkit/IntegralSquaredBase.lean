module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Definedness of the linear base after completing a square -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- An integral order on the square base needs no cut, provided the original
power is defined and the multiplier in the square identity is nonzero. -/
theorem InterpretationLaws.squared_base_pow_defined (L : InterpretationLaws I P) {u w c p : 𝕜}
    (hp : ∃ n : ℤ, 2 * p = n) (hu : P.powDefined u p) (hc : c ≠ 0) (h : c * u = w ^ 2) :
    P.powDefined w (2 * p) := by
  obtain ⟨n, hn⟩ := hp
  rw [hn]
  exact L.pow.int_defined _ _ fun hw => mul_ne_zero hc (L.pow.ne_zero _ _ hu) (by simp [h, hw])

end OSR.Toolkit
