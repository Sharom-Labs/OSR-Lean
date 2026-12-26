module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace OSR.Toolkit

variable {𝕜 : Type} [Field 𝕜]

/-- Recombine two simple fractions and certify that their denominators are
nonzero from the factorization of the original denominator. -/
theorem partial_fractions_with_numerator {u v s Q A B w n : 𝕜}
    (hs : s ≠ 0) (hQ : Q ≠ 0) (hprod : u * v = s * Q) (hnum : A * v + B * u = s * n) :
    u ≠ 0 ∧ v ≠ 0 ∧ A * (w * u⁻¹) + B * (w * v⁻¹) = w * n * Q⁻¹ := by
  have huv : u * v ≠ 0 := hprod ▸ mul_ne_zero hs hQ
  have hu := left_ne_zero_of_mul huv
  have hv := right_ne_zero_of_mul huv
  refine ⟨hu, hv, ?_⟩
  calc
    A * (w * u⁻¹) + B * (w * v⁻¹) = w * (A * v + B * u) * (u * v)⁻¹ := by
      field_simp
    _ = w * n * Q⁻¹ := by rw [hnum, hprod]; field_simp

/-- The constant-numerator case, with an arbitrary common weight. -/
theorem weighted_partial_fractions {u v s Q A B w : 𝕜}
    (hs : s ≠ 0) (hQ : Q ≠ 0) (hprod : u * v = s * Q) (hnum : A * v + B * u = s) :
    u ≠ 0 ∧ v ≠ 0 ∧ A * (w * u⁻¹) + B * (w * v⁻¹) = w * Q⁻¹ := by
  simpa only [mul_one] using partial_fractions_with_numerator (w := w) (n := 1) hs hQ hprod
    (by simpa only [mul_one] using hnum)

end OSR.Toolkit
