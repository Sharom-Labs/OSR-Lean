module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.TypeStar
import OSR.Toolkit.EllipticReal

@[expose] public section

/-! # Primitives for nested quadratic roots

The primitive for `R² = a+bS`, `S² = c+d x²`, `a²=b²c` has a removable
real singularity when the outer root vanishes at the center. -/

namespace OSR.Toolkit

open Filter Topology

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_const_add_mul_square (c d x : 𝕜) :
    HasDerivAt (fun y => c + d * y ^ 2) (2 * d * x) x := by
  convert (((hasDerivAt_id' x).fun_pow 2).const_mul d).const_add c using 1
  ring

theorem hasDerivAt_nested_quadratic_root_ratio [CharZero 𝕜] {a b c d x : 𝕜} {S R : 𝕜 → 𝕜}
    (h : a ^ 2 = b ^ 2 * c) (hS : S x ^ 2 = c + d * x ^ 2)
    (hR : R x ^ 2 = a + b * S x) (hS0 : S x ≠ 0) (hR0 : R x ≠ 0)
    (hd : HasDerivAt R (b * d * x / (2 * S x * R x)) x) :
    HasDerivAt (fun y => (2 / 3) * (y * R y + a * (y / R y))) (R x) x := by
  refine ((((hasDerivAt_id' x).fun_mul hd).fun_add
    (((hasDerivAt_id' x).fun_div hd hR0).const_mul a)).const_mul (2 / 3)).congr_deriv ?_
  have hprod : b ^ 2 * d * x ^ 2 = R x ^ 2 * (R x ^ 2 - 2 * a) := by
    rw [hR]
    linear_combination -b ^ 2 * hS + h
  field_simp
  linear_combination (norm := ring1) S x * hprod + b * d * x ^ 2 * hR

/-- On the nonzero-root chart, simplify the printed primitive to a single
ratio with the same chosen root as the integrand. -/
theorem nested_quadratic_printed_eq [CharZero 𝕜] {a b c d x S R : 𝕜}
    (h : a ^ 2 = b ^ 2 * c) (hS : S ^ 2 = c + d * x ^ 2)
    (hR : R ^ 2 = a + b * S) (hR0 : R ≠ 0) :
    2 * b ^ 2 * d * x ^ 3 / (3 * R ^ 3) + 2 * a * x / R = (2 / 3) * (x * R + a * (x / R)) := by
  have hprod : b ^ 2 * d * x ^ 2 = R ^ 2 * (R ^ 2 - 2 * a) := by
    rw [hR]
    linear_combination -b ^ 2 * hS + h
  field_simp
  linear_combination x * hprod

end Field

/-- The polynomial under the inner square root is strictly positive on any
open real interval where the source is defined. -/
theorem nested_quadratic_inner_pos {c d x : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, 0 ≤ c + d * y ^ 2) : 0 < c + d * x ^ 2 := by
  by_cases hx : x = 0
  · simpa [hx] using (lt_of_le_of_ne h.self_of_nhds (by simpa [hx] using hc.symm))
  · exact pos_of_eventually_nonneg_of_hasDerivAt_ne_zero
      (f := fun y => c + d * y ^ 2) (hasDerivAt_const_add_mul_square c d x)
      (mul_ne_zero (mul_ne_zero two_ne_zero hd) hx) h

end OSR.Toolkit
