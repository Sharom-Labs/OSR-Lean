module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Integral powers of the factors of a defined power base -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- If a source power exists and its order is integral, any two factors of
    its nonzero base have the same power without a cut restriction. -/
theorem InterpretationLaws.factor_powers_defined_of_int (L : InterpretationLaws I P)
    {u a v w p : 𝕜} (hp : ∃ n : ℤ, p = n) (hu : P.powDefined u p)
    (e : u = a * (v * w)) : P.powDefined v p ∧ P.powDefined w p := by
  obtain ⟨n, rfl⟩ := hp
  have hn := e ▸ L.pow.ne_zero _ _ hu
  exact ⟨L.pow.int_defined _ n (left_ne_zero_of_mul (right_ne_zero_of_mul hn)),
    L.pow.int_defined _ n (right_ne_zero_of_mul (right_ne_zero_of_mul hn))⟩

end OSR.Toolkit
