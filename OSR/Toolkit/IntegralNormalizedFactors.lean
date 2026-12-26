module

public import OSR.Toolkit.IntegralFactoredProducts
public import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.IntegralProportionalPowers

@[expose] public section

/-! # Integral orders of factors of normalized polynomial bases -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Normalizing by a nonzero constant preserves the order's domain if the
order is integral or the constant is positive. -/
theorem InterpretationLaws.normalized_power_defined (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {u v c n : 𝕜} (hc : c ≠ 0)
    (hn : (∃ i : ℤ, n = i) ∨ I.lt 0 c) (hu : P.powDefined u n) (he : u = c * v) :
    P.powDefined v n := by
  rcases hn with hn | hn
  · exact L.proportional_pow_defined_of_int hn hu he
  · have e : c⁻¹ * u = v := by rw [he, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact e ▸ J.mul_pos _ _ _ (J.pos_inv _ hn) hu

/-- A defined integral power of a product with one repeated factor yields
both the simple power and the doubled power on the repeated factor. -/
theorem InterpretationLaws.cubic_factor_powers_defined (L : InterpretationLaws I P)
    {u c v w p : 𝕜} (hp : ∃ j : ℤ, p = j) (hu : P.powDefined u p)
    (e : u = c * v * w ^ 2) : P.powDefined v p ∧ P.powDefined w (2 * p) := by
  obtain ⟨j, rfl⟩ := hp
  have h := e ▸ L.pow.ne_zero _ _ hu
  have hw : w ≠ 0 := fun h0 => right_ne_zero_of_mul h (by simp [h0])
  refine ⟨L.pow.int_defined _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)), ?_⟩
  exact_mod_cast L.pow.int_defined w (2 * j) hw

end OSR.Toolkit
