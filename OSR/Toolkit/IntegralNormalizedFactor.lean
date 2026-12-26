module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.IntegralScaledFactor

@[expose] public section

/-! # Quotients of proportional bases at integral order -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- The normalized power is defined, and its ratio with the source power is
constant, including at a negative real normalized base. -/
theorem InterpretationLaws.integral_normalized_ratio {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {u z c p : 𝕜} (hp : ∃ j : ℤ, p = j) (hu : P.powDefined u p) (e : u = c * z) :
    P.powDefined z p ∧ P.pow z p ≠ 0 ∧
      P.pow u p * (P.pow z p)⁻¹ = P.pow c p ∧ P.pow c p * P.pow z p = P.pow u p := by
  obtain ⟨j, rfl⟩ := hp
  obtain ⟨_, hz, h⟩ := L.integral_scaled_power e hu
  have h0 := L.pow_ne hz
  have eq := h 0
  simp only [add_zero] at eq
  rw [← L.pow.pow_int c j] at eq
  refine ⟨hz, h0, ?_, eq.symm⟩
  rw [eq, mul_inv_cancel_right₀ h0]

end OSR.Toolkit
