module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import OSR.Toolkit.MathlibImports

@[expose] public section

/-!
# Radicands `a + b s` and `c + d s` with `b c + a d = 0` and `a² = b²`

The product of the radicands is `a c C²`, where `s` and `C` are the sine and the cosine of the same angle.
-/

namespace OSR.Toolkit

theorem conjugate_sine_radicands {𝕜 : Type} [Field 𝕜] {a b c d s C : 𝕜} (h1 : b * c + a * d = 0) (h2 : a ^ 2 + -1 * b ^ 2 = 0)
    (q : s ^ 2 + C ^ 2 = 1) (A0 : a + b * s ≠ 0) (C0 : c + d * s ≠ 0) :
    C ≠ 0 ∧ (a + b * s) * (c + d * s) = a * c * C ^ 2 ∧ b * (c + d * s) + d * (a + b * s) = -2 * (a * c) * s := by
  have b0 : b ≠ 0 := by
    rintro rfl
    exact A0 (by rw [pow_eq_zero_iff two_ne_zero |>.1 (show a ^ 2 = 0 by linear_combination h2)]; ring)
  have bd : b * d = -(a * c) := mul_left_cancel₀ b0 (by linear_combination a * h1 - d * h2)
  have e1 : (a + b * s) * (c + d * s) = a * c * C ^ 2 := by linear_combination s * h1 + s ^ 2 * bd - a * c * q
  refine ⟨fun h => mul_ne_zero A0 C0 (by rw [e1, h]; ring), e1, by linear_combination h1 + 2 * s * bd⟩

theorem conjugate_sine_logarithmic_slope_eq_zero {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b c d s C f : 𝕜} (h1 : b * c + a * d = 0) (h2 : a ^ 2 + -1 * b ^ 2 = 0)
    (q : s ^ 2 + C ^ 2 = 1) (A0 : a + b * s ≠ 0) (C0 : c + d * s ≠ 0) :
    -s * f * C⁻¹ + -1 * (2⁻¹ * (b * (C * f) * (a + b * s)⁻¹) + 2⁻¹ * (d * (C * f) * (c + d * s)⁻¹)) = 0 := by
  obtain ⟨c0, e1, e2⟩ := conjugate_sine_radicands h1 h2 q A0 C0
  have K0 := e1 ▸ mul_ne_zero A0 C0
  have i1 : (a + b * s)⁻¹ = (c + d * s) * (a * c * C ^ 2)⁻¹ := by rw [← e1, mul_inv, mul_comm (a + b * s)⁻¹, ← mul_assoc, mul_inv_cancel₀ C0, one_mul]
  have i2 : (c + d * s)⁻¹ = (a + b * s) * (a * c * C ^ 2)⁻¹ := by rw [← e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ A0, one_mul]
  have ac : a * c ≠ 0 := left_ne_zero_of_mul K0
  rw [i1, i2, show -s * f * C⁻¹ + -1 * (2⁻¹ * (b * (C * f) * ((c + d * s) * (a * c * C ^ 2)⁻¹)) +
    2⁻¹ * (d * (C * f) * ((a + b * s) * (a * c * C ^ 2)⁻¹))) = -s * f * C⁻¹ - 2⁻¹ * (C * f) * (a * c * C ^ 2)⁻¹ *
      (b * (c + d * s) + d * (a + b * s)) by ring, e2]
  generalize a * c = k at *
  field_simp
  ring

end OSR.Toolkit
