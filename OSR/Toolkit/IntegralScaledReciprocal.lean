module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Integral powers of a reciprocally related pair with the same scale -/

namespace OSR.Toolkit
open OSR.Calculus OSR.FractionalPower

/-- A defined power of `u` supplies nonvanishing of the scale and the reciprocal
base when `u*v=g²` and the scale is known not to vanish. Integral powers of the
pair then multiply to the corresponding power of the scale. -/
theorem InterpretationLaws.integral_scaled_reciprocal {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {u v g p : 𝕜} (hd : P.powDefined u p) (hg : g ≠ 0) (h : u * v = g ^ 2) :
    v ≠ 0 ∧ ∀ k : ℤ,
      P.powDefined u (k : 𝕜) ∧ P.powDefined v (k : 𝕜) ∧ P.powDefined g ((2 * k : ℤ) : 𝕜) ∧
      P.pow u (k : 𝕜) * P.pow v (k : 𝕜) = P.pow g ((2 * k : ℤ) : 𝕜) := by
  have hu := L.pow.ne_zero _ _ hd
  have hv : v ≠ 0 := fun hv => pow_ne_zero 2 hg (by simpa [hv] using h.symm)
  refine ⟨hv, fun k => ⟨L.pow.int_defined _ _ hu, L.pow.int_defined _ _ hv,
    L.pow.int_defined _ _ hg, ?_⟩⟩
  rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, ← mul_zpow, h, ← zpow_natCast, ← zpow_mul]
  rfl

end OSR.Toolkit
