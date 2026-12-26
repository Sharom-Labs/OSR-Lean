module

public import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-! # Powers of a nonzero coordinate at integral orders -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A nonzero coordinate admits an integral power regardless of its argument. -/
theorem PowerEquals.of_integral_order (L : InterpretationLaws I P) {x p : 𝕜}
    (hx : x ≠ 0) (hp : ∃ j : ℤ, p = j) : PowerEquals P x p (P.pow x p) := by
  obtain ⟨j, rfl⟩ := hp
  exact ⟨L.pow.int_defined _ _ hx, rfl⟩

end OSR.Toolkit
