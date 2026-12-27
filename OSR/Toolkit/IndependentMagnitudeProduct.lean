module

public import OSR.Toolkit.MagnitudePowerTransfer

@[expose] public section

/-! # Combine the common part of two exponents on the magnitude of a product -/

namespace OSR.Toolkit.IndependentMagnitudeProduct
open OSR OSR.FractionalPower OSR.Toolkit.MagnitudePowerTransfer

/-- Keep both phases at their original exponent and combine the common magnitude power. -/
def redistributed (u v z p q : Expr) : Expr :=
  mul (mul (.pow (phase u) p) (.pow (phase v) q))
    (mul (.pow (magnitude u) (add p (mul (.int (-1)) q))) (.pow (magnitude z) q))

/-- This rearrangement works without comparing or subtracting the arguments of the bases. -/
theorem redistribute_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) {u v z p q : 𝕜}
    (hz : z = u * v) (hu : P.powDefined u p) (hv : P.powDefined v q) :
    let a := I.fn .abs u
    let b := I.fn .abs v
    a ≠ 0 ∧ b ≠ 0 ∧ P.powDefined (u * a⁻¹) p ∧ P.powDefined (v * b⁻¹) q ∧
      P.powDefined a (p + -1 * q) ∧ P.powDefined (I.fn .abs z) q ∧
      (P.pow (u * a⁻¹) p * P.pow (v * b⁻¹) q) * (P.pow a (p + -1 * q) * P.pow (I.fn .abs z) q) =
        P.pow u p * P.pow v q := by
  dsimp only
  have hu0 := L.pow.ne_zero _ _ hu
  have hv0 := L.pow.ne_zero _ _ hv
  have ha := S.pos hu0
  have hb := S.pos hv0
  obtain ⟨hup, eu⟩ := S.split hu
  obtain ⟨hvp, ev⟩ := S.split hv
  refine ⟨L.pow.ne_zero _ _ (S.powPos (p := p) ha), L.pow.ne_zero _ _ (S.powPos (p := q) hb),
    hup, hvp, S.powPos ha, S.powPos (S.pos (hz ▸ mul_ne_zero hu0 hv0)), ?_⟩
  rw [hz, S.absMul, S.mulPow ha hb, ← eu, ← ev]
  rw [← mul_assoc (P.pow (I.fn .abs u) (p + -1 * q)), ← S.addPow ha,
    show p + -1 * q + q = p by ring]
  ring

end OSR.Toolkit.IndependentMagnitudeProduct
