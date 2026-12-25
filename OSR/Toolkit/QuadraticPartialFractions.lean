module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import OSR.Toolkit.MathlibImports

@[expose] public section

/-!
# Partial fractions over the roots of a quadratic

With `r ^ 2 = b ^ 2 - 4 a c`, the quotients `1 / (a + b y + c y ^ 2)` and `(A + B y) / (a + b y + c y ^ 2)` as sums of
two fractions with the denominators `b ± r + 2 c y`.
-/

namespace OSR.Toolkit

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {a b c r y : 𝕜}

theorem quadratic_factors_ne_zero (hr : r ^ 2 = b ^ 2 + -1 * 4 * a * c) (c0 : c ≠ 0)
    (h : a + b * y + c * y ^ 2 ≠ 0) : b + -1 * r + 2 * c * y ≠ 0 ∧ b + r + 2 * c * y ≠ 0 := by
  have e : (b + -1 * r + 2 * c * y) * (b + r + 2 * c * y) = 4 * c * (a + b * y + c * y ^ 2) := by
    linear_combination -hr
  exact mul_ne_zero_iff.1 (e ▸ mul_ne_zero (mul_ne_zero (by norm_num) c0) h)

theorem quadratic_inv (hr : r ^ 2 = b ^ 2 + -1 * 4 * a * c) (c0 : c ≠ 0) :
    (a + b * y + c * y ^ 2)⁻¹ = 4 * c * ((b + -1 * r + 2 * c * y)⁻¹ * (b + r + 2 * c * y)⁻¹) := by
  have e : (b + -1 * r + 2 * c * y) * (b + r + 2 * c * y) = 4 * c * (a + b * y + c * y ^ 2) := by
    linear_combination -hr
  have h4 : (4 * c : 𝕜) ≠ 0 := mul_ne_zero (by norm_num) c0
  rw [← mul_inv, e, mul_inv (4 * c), mul_inv_cancel_left₀ h4]

/-- `1/(a + b y + c y²) = 2 c/r · 1/(b - r + 2 c y) - 2 c/r · 1/(b + r + 2 c y)`. -/
theorem quadratic_partial_fractions (hr : r ^ 2 = b ^ 2 + -1 * 4 * a * c) (r0 : r ≠ 0) (c0 : c ≠ 0)
    (h : a + b * y + c * y ^ 2 ≠ 0) : b + -1 * r + 2 * c * y ≠ 0 ∧ b + r + 2 * c * y ≠ 0 ∧
      2 * c * r⁻¹ * (b + -1 * r + 2 * c * y)⁻¹ - 2 * c * r⁻¹ * (b + r + 2 * c * y)⁻¹ =
        (a + b * y + c * y ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := quadratic_factors_ne_zero hr c0 h
  refine ⟨h1, h2, ?_⟩
  rw [quadratic_inv hr c0]
  have hP := inv_mul_cancel₀ h1
  have hQ := inv_mul_cancel₀ h2
  have hR := inv_mul_cancel₀ r0
  generalize (b + -1 * r + 2 * c * y)⁻¹ = P at *
  generalize (b + r + 2 * c * y)⁻¹ = Q at *
  generalize r⁻¹ = R at *
  linear_combination -2 * c * R * P * hQ + 2 * c * R * Q * hP + 4 * c * P * Q * hR

/-- `(A + B y)/(a + b y + c y²) = (B + s) · 1/(b + r + 2 c y) + (B - s) · 1/(b - r + 2 c y)` with `s = (b B - 2 A c)/r`. -/
theorem quadratic_partial_fractions_linear (A B : 𝕜) (hr : r ^ 2 = b ^ 2 + -1 * 4 * a * c) (r0 : r ≠ 0) (c0 : c ≠ 0)
    (h : a + b * y + c * y ^ 2 ≠ 0) : b + -1 * r + 2 * c * y ≠ 0 ∧ b + r + 2 * c * y ≠ 0 ∧
      (B + (b * B + -1 * 2 * A * c) * r⁻¹) * (b + r + 2 * c * y)⁻¹ +
          (B - (b * B + -1 * 2 * A * c) * r⁻¹) * (b + -1 * r + 2 * c * y)⁻¹ =
        (A + B * y) * (a + b * y + c * y ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := quadratic_factors_ne_zero hr c0 h
  refine ⟨h1, h2, ?_⟩
  rw [quadratic_inv hr c0]
  have hP := inv_mul_cancel₀ h1
  have hQ := inv_mul_cancel₀ h2
  have hR := inv_mul_cancel₀ r0
  generalize (b + -1 * r + 2 * c * y)⁻¹ = P at *
  generalize (b + r + 2 * c * y)⁻¹ = Q at *
  generalize r⁻¹ = R at *
  linear_combination ((b * B + -1 * 2 * A * c) * R - B) * P * hQ - ((b * B + -1 * 2 * A * c) * R + B) * Q * hP -
    2 * (b * B + -1 * 2 * A * c) * P * Q * hR

end OSR.Toolkit
