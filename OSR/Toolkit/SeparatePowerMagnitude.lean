module

public import OSR.Toolkit.MagnitudePowerTransfer

@[expose] public section

/-! # Move a constant magnitude out of a power without changing its phase -/

namespace OSR.Toolkit.SeparatePowerMagnitude
open OSR OSR.FractionalPower OSR.Toolkit.MagnitudePowerTransfer

/-- The factor left inside the integral: the phase of the original base times a normalized magnitude. -/
def normalized (a w p : Expr) : Expr :=
  mul (.pow (phase (mul a w)) p) (.pow (magnitude w) p)

theorem values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) {a w p : 𝕜} (hz : P.powDefined (a*w) p) :
    let z := a*w
    I.fn .abs z ≠ 0 ∧ P.powDefined (z * (I.fn .abs z)⁻¹) p ∧
    P.powDefined (I.fn .abs a) p ∧ P.powDefined (I.fn .abs w) p ∧
    P.pow (I.fn .abs a) p * (P.pow (z * (I.fn .abs z)⁻¹) p * P.pow (I.fn .abs w) p) = P.pow z p := by
  dsimp only
  have hz0 := L.pow.ne_zero _ _ hz
  have ha := S.pos (left_ne_zero_of_mul hz0)
  have hw := S.pos (right_ne_zero_of_mul hz0)
  obtain ⟨hp, hsplit⟩ := S.split hz
  refine ⟨L.pow.ne_zero _ _ (S.powPos (p := p) (S.pos hz0)), hp, S.powPos ha, S.powPos hw, ?_⟩
  calc
    _ = P.pow ((a*w) * (I.fn .abs (a*w))⁻¹) p * (P.pow (I.fn .abs a) p * P.pow (I.fn .abs w) p) := by ring
    _ = P.pow (a*w) p := by rw [← S.mulPow ha hw, ← S.absMul, hsplit]

end OSR.Toolkit.SeparatePowerMagnitude
