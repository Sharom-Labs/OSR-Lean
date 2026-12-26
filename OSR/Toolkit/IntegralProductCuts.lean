module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Integral powers of a product of two defined power bases -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- If the two source powers exist and their order is integral, the power of
    their product exists without a branch-cut test. -/
theorem InterpretationLaws.mul_pow_defined_of_int (L : InterpretationLaws I P)
    {u v z p : 𝕜} (hp : ∃ n : ℤ, p = n) (hu : P.powDefined u p) (hv : P.powDefined v p)
    (e : z = u * v) : P.powDefined z p := by
  obtain ⟨n, rfl⟩ := hp
  exact L.pow.int_defined _ n (e ▸ mul_ne_zero (L.pow.ne_zero _ _ hu) (L.pow.ne_zero _ _ hv))

end OSR.Toolkit
