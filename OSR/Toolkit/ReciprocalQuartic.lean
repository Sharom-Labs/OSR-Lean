module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.TypeStar

@[expose] public section

/-! # Reciprocal quartic with the odd centered coefficient zero

Under the coefficient equation, the numerator in the reciprocal coordinate
is an even quartic. The Jacobian has the same denominator as the printed
rule, and no power needs to be split across that denominator. -/

namespace OSR.Toolkit

section
variable {K : Type*} [Field K] [CharZero K]

def quarticReciprocalBase (a b c d e y : K) : K :=
  a * (-3 * b ^ 4 + 16 * a * b ^ 2 * c - 64 * a ^ 2 * b * d + 256 * a ^ 3 * e -
    32 * a ^ 2 * (3 * b ^ 2 - 8 * a * c) * y ^ 2 + 256 * a ^ 4 * y ^ 4) / (b - 4 * a * y) ^ 4

theorem quartic_reciprocal_denominator {a b x : K} (ha : a ≠ 0) (hx : x ≠ 0) :
    b - 4 * a * (b / (4 * a) + x⁻¹) = -4 * a / x := by
  field_simp
  ring

theorem quartic_reciprocal_base {a b c d e x : K} (ha : a ≠ 0) (hx : x ≠ 0)
    (hd : b ^ 3 - 4 * a * b * c + 8 * a ^ 2 * d = 0) :
    quarticReciprocalBase a b c d e (b / (4 * a) + x⁻¹) =
      a + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 := by
  unfold quarticReciprocalBase
  rw [quartic_reciprocal_denominator ha hx]
  field_simp
  linear_combination -2048 * x ^ 3 * (4 * a + b * x) * hd

theorem quartic_reciprocal_jacobian {a b x : K} (ha : a ≠ 0) (hx : x ≠ 0) :
    (-16 * a ^ 2) * ((b - 4 * a * (b / (4 * a) + x⁻¹)) ^ 2)⁻¹ * (-(x ^ 2)⁻¹) = 1 := by
  rw [quartic_reciprocal_denominator ha hx]
  field_simp
  ring

end

theorem hasStrictDerivAt_quartic_reciprocal_coord {K : Type*} [NontriviallyNormedField K]
    (k : K) {x : K} (hx : x ≠ 0) :
    HasStrictDerivAt (fun z => k + z⁻¹) (-(x ^ 2)⁻¹) x := by
  simpa using (hasStrictDerivAt_inv hx).const_add k

end OSR.Toolkit
