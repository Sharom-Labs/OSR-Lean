module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LocallyConstantQuotients

@[expose] public section

/-! # Squared binomial normalizations at a half-integral order -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower

/-- For `u = a*w^2`, definedness of the source power implies `w ≠ 0`.
When `2*p` is integral this is enough for the new power, regardless of the slit. -/
theorem InterpretationLaws.squared_normalization_defined_of_int {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {u a w p : 𝕜} (hp : ∃ j : ℤ, 2*p = j) (hu : P.powDefined u p)
    (e : u = a*w^2) : P.powDefined w (2*p) := by
  obtain ⟨j, hj⟩ := hp
  rw [hj]
  exact L.pow.int_defined _ _ (fun hw => L.pow.ne_zero _ _ hu (by rw [e, hw]; simp))

end OSR.Toolkit
