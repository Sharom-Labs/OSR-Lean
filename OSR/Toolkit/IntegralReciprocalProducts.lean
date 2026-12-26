module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Integral powers when two bases have a constant product -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower

/-- A defined source power on one factor of a nonzero product gives integral
powers on the other factor, including across its cut. -/
theorem InterpretationLaws.integral_reciprocal_product {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {u v g p : 𝕜} (hd : P.powDefined u p) (hg : g ≠ 0) (h : u * v = g) :
    ∀ k : ℤ, P.powDefined u (k : 𝕜) ∧ P.powDefined v (k : 𝕜) ∧
      P.powDefined g (k : 𝕜) ∧ P.pow u (k : 𝕜) * P.pow v (k : 𝕜) = P.pow g (k : 𝕜) := by
  have hv : v ≠ 0 := fun hv => hg (by simpa [hv] using h.symm)
  intro k
  refine ⟨L.pow.int_defined _ _ (L.pow.ne_zero _ _ hd), L.pow.int_defined _ _ hv,
    L.pow.int_defined _ _ hg, ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, ← mul_zpow, h]

end OSR.Toolkit
