module

public import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.FactorSlope

@[expose] public section

/-! # Reciprocal powers on the whole source domain -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- For a reciprocal rewrite the extracted factor is exactly 1 even on the
negative ray: a source power there already enforces an integral order. -/
theorem InterpretationLaws.reciprocal_power_factor {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {u v p K : 𝕜} (hv : v = u⁻¹)
    (hu : P.powDefined u p) (hK : ∃ k : ℤ, K = k) :
    let e := p + -1 * K
    v ≠ 0 ∧ P.powDefined u e ∧ P.powDefined v e ∧ P.powDefined v p ∧ P.powDefined v (-p) ∧
      P.pow v p ≠ 0 ∧ (P.pow v p)⁻¹ = P.pow u p ∧ P.pow v (-p) = P.pow u p ∧
      P.pow u e * P.pow v e = 1 := by
  obtain ⟨k, rfl⟩ := hK
  subst v
  dsimp only
  obtain ⟨de, _⟩ := L.pow_exponent_split (k := k) rfl hu
  obtain ⟨dn, en⟩ := J.inv _ _ hu
  obtain ⟨dp, ep⟩ := J.inv _ _ (L.pow_neg_defined hu)
  obtain ⟨df, ef⟩ := J.inv _ _ (L.pow_neg_defined de)
  simp only [neg_neg] at dp ep df ef
  rw [L.pow_neg hu] at ep
  rw [L.pow_neg de] at ef
  refine ⟨inv_ne_zero (L.pow.ne_zero _ _ hu), de, df, dp, dn, L.pow_ne dp, ?_, en, ?_⟩
  · rw [ep, inv_inv]
  · rw [ef, mul_inv_cancel₀ (L.pow_ne de)]

end OSR.Toolkit
