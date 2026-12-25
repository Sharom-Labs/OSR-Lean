module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Ring.Int.Defs

@[expose] public section
noncomputable section

/-! # Integer powers of products of squares -/

namespace OSR.Toolkit

variable {K : Type} [Field K]

theorem zpow_sq_mul_sq (x y : K) (j : ℤ) : (x ^ 2 * y ^ 2) ^ j = (x ^ j) ^ 2 * (y ^ j) ^ 2 := by
  rw [← mul_pow, ← mul_pow, ← mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm j]

theorem mul_sq_mul_sq_zpow (x y z : K) (j : ℤ) :
    ((x * y) ^ 2 * z ^ 2) ^ j = (x ^ j * y ^ j) ^ 2 * (z ^ j) ^ 2 := by
  rw [zpow_sq_mul_sq, mul_zpow]

theorem zpow_add_two_mul_add {z : K} (h : z ≠ 0) (k j : ℤ) (n : ℕ) :
    z ^ (k + 2 * j + n) = z ^ k * (z ^ j) ^ 2 * z ^ n := by
  rw [zpow_add₀ h, zpow_add₀ h, mul_comm 2 j, zpow_mul, zpow_natCast]
  norm_cast

end OSR.Toolkit
