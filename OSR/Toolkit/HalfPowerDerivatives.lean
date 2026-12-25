module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import OSR.Toolkit.MathlibImports

@[expose] public section

/-!
# Derivatives of products with a square root of `a + b sin u`, where `a² = b²`

`cos u (c + d sin u)^(n + 1) / √(a + b sin u)` and `cot u (d csc u)^n / √(a + b csc u)` have derivatives of the form
`√(a + b s) X (A + B s)`, where `X` is the power with the exponent `n`. The theorems are identities in a field: `s`
and `C` are the sine and cosine, `u` and `T` the cosecant and cotangent, `r` is the square root, and `X` the power.
-/

namespace OSR.Toolkit

theorem sine_half_power_derivative_identity {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b c d A B n s C r X f : 𝕜}
    (h : a ^ 2 + -1 * b ^ 2 = 0) (b0 : b ≠ 0) (d0 : d ≠ 0) (f0 : f ≠ 0) (k0 : 2 * n + 3 ≠ 0) (r0 : r ≠ 0)
    (hr : r ^ 2 = a + b * s) (q : s ^ 2 + C ^ 2 = 1)
    (hA : A * b * d * (2 * n + 3) + -1 * B * (b * c + -1 * 2 * a * d * (n + 1)) = 0) :
    (-2 * b * B * (-s * f) * (X * (c + d * s)) + -2 * b * B * C * ((n + 1) * X * (d * (C * f)))) *
        (d * f * (2 * n + 3) * r)⁻¹ + -2 * b * B * C * (X * (c + d * s)) * (-1 * ((d * f * (2 * n + 3) * r) ^ 2)⁻¹ *
          (d * f * (2 * n + 3) * (2⁻¹ * (r * (a + b * s)⁻¹) * (b * (C * f))))) = r * X * (A + B * s) := by
  have hC : b ^ 2 * C ^ 2 = (a - b * s) * (a + b * s) := by linear_combination b ^ 2 * q - h
  have hN : B * (2 * b * s * (c + d * s) * (a + b * s) - 2 * b * (n + 1) * d * C ^ 2 * (a + b * s) + b ^ 2 * C ^ 2 * (c + d * s)) * b =
      (A + B * s) * b * d * (2 * n + 3) * (a + b * s) ^ 2 := by
    linear_combination B * (-2 * (n + 1) * d * (a + b * s) + b * (c + d * s)) * hC - (a + b * s) ^ 2 * hA
  have w0 : a + b * s ≠ 0 := hr ▸ pow_ne_zero 2 r0
  generalize c + d * s = v at *
  generalize a + b * s = w at *
  generalize 2 * n + 3 = k at *
  have key : (-2 * b * B * (-s * f) * (X * v) + -2 * b * B * C * ((n + 1) * X * (d * (C * f)))) * (d * f * k * r)⁻¹ +
      -2 * b * B * C * (X * v) * (-1 * ((d * f * k * r) ^ 2)⁻¹ * (d * f * k * (2⁻¹ * (r * w⁻¹) * (b * (C * f))))) =
      X * (B * (2 * b * s * v * w - 2 * b * (n + 1) * d * C ^ 2 * w + b ^ 2 * C ^ 2 * v)) / (d * k * r * w) := by
    field_simp
    ring
  rw [key, div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero d0 k0) r0) w0)]
  refine mul_left_cancel₀ b0 ?_
  linear_combination X * hN - X * (A + B * s) * b * d * k * w * hr

theorem cosecant_half_power_derivative_identity {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {a b d A B n u T r X f : 𝕜}
    (h : a ^ 2 + -1 * b ^ 2 = 0) (b0 : b ≠ 0) (du : d * u ≠ 0) (f0 : f ≠ 0) (k0 : 2 * n + 1 ≠ 0) (r0 : r ≠ 0)
    (hr : r ^ 2 = a + b * u) (q : u ^ 2 = 1 + T ^ 2) (hA : A * b * (2 * n + 1) + 2 * a * B * n = 0) :
    (-2 * b * B * (-(1 + T ^ 2) * f) * X + -2 * b * B * T * (n * (X * (d * u)⁻¹) * (d * (-(u * T) * f)))) *
        (f * (2 * n + 1) * r)⁻¹ + -2 * b * B * T * X * (-1 * ((f * (2 * n + 1) * r) ^ 2)⁻¹ *
          (f * (2 * n + 1) * (2⁻¹ * (r * (a + b * u)⁻¹) * (b * (-(u * T) * f))))) = r * X * (A + B * u) := by
  have hT : b ^ 2 * T ^ 2 = -(a - b * u) * (a + b * u) := by linear_combination -b ^ 2 * q + h
  have hN : B * (2 * b * u ^ 2 * (a + b * u) + 2 * b * n * T ^ 2 * (a + b * u) - b ^ 2 * u * T ^ 2) * b =
      (A + B * u) * b * (2 * n + 1) * (a + b * u) ^ 2 := by
    linear_combination B * (2 * n * (a + b * u) - b * u) * hT - (a + b * u) ^ 2 * hA
  have w0 : a + b * u ≠ 0 := hr ▸ pow_ne_zero 2 r0
  obtain ⟨d0, u0⟩ := mul_ne_zero_iff.1 du
  rw [← q]
  generalize a + b * u = w at *
  generalize 2 * n + 1 = k at *
  have key : (-2 * b * B * (-u ^ 2 * f) * X + -2 * b * B * T * (n * (X * (d * u)⁻¹) * (d * (-(u * T) * f)))) *
        (f * k * r)⁻¹ + -2 * b * B * T * X * (-1 * ((f * k * r) ^ 2)⁻¹ *
          (f * k * (2⁻¹ * (r * w⁻¹) * (b * (-(u * T) * f))))) =
      X * (B * (2 * b * u ^ 2 * w + 2 * b * n * T ^ 2 * w - b ^ 2 * u * T ^ 2)) / (k * r * w) := by
    field_simp
    ring
  rw [key, div_eq_iff (mul_ne_zero (mul_ne_zero k0 r0) w0)]
  refine mul_left_cancel₀ b0 ?_
  linear_combination X * hN - X * (A + B * u) * b * k * w * hr

end OSR.Toolkit
