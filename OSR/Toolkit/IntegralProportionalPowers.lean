module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # An integral power of a proportional base -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- At an integral order, the power of the second base exists once the
first base is nonzero and the proportionality factor is nonzero. -/
theorem InterpretationLaws.proportional_pow_defined_of_int {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {u v k p : 𝕜} (hp : ∃ n : ℤ, p = n) (hu : P.powDefined u p) (e : u = k * v) :
    P.powDefined v p := by
  obtain ⟨n, rfl⟩ := hp
  exact L.pow.int_defined _ n fun hv => L.pow.ne_zero _ _ hu (by rw [e, hv, mul_zero])

end OSR.Toolkit
