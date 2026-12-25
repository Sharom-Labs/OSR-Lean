module

public import Mathlib.Analysis.Real.Sqrt
import OSR.Toolkit.AbsoluteFactors

@[expose] public section

namespace OSR.Toolkit

/-- The two normalized factors of an even quartic, for `q² = b² - 4ac`. -/
theorem quartic_unit_factors {a b c q : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hq : q ^ 2 = b ^ 2 + -1 * 4 * a * c) :
    b + -1 * q ≠ 0 ∧ b + q ≠ 0 ∧ ∀ x,
      a + b * x ^ 2 + c * x ^ 4 = a * ((1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹) * (1 + 2 * c * x ^ 2 * (b + q)⁻¹)) := by
  have hq' : q ^ 2 = b ^ 2 - 4 * a * c := by linear_combination hq
  obtain ⟨hp, hm, -⟩ := quadratic_by_roots (X := 0) hq' ha hc
  refine ⟨hm, hp, fun x => ?_⟩
  rw [mul_comm (1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹), ← (quadratic_by_roots (X := x ^ 2) hq' ha hc).2.2]
  ring

/-- The absolute square roots of both factors give a constant ratio to the positive square root of the quartic. -/
theorem sqrt_abs_mul_sqrt_abs_mul_inv_sqrt_of_pos {T a u v : ℝ} (h : T = a * (u * v)) (hT : 0 < T) :
    0 < |u| ∧ 0 < |v| ∧ Real.sqrt |u| * Real.sqrt |v| * (Real.sqrt T)⁻¹ = (Real.sqrt |a|)⁻¹ := by
  have a0 : a ≠ 0 := fun z => hT.ne' (by rw [h, z]; ring)
  have u0 : u ≠ 0 := fun z => hT.ne' (by rw [h, z]; ring)
  have v0 : v ≠ 0 := fun z => hT.ne' (by rw [h, z]; ring)
  refine ⟨abs_pos.2 u0, abs_pos.2 v0, ?_⟩
  have e : T = |a| * (|u| * |v|) := by rw [← abs_mul, ← abs_mul, ← h, abs_of_pos hT]
  have h1 := (Real.sqrt_pos.2 (abs_pos.2 a0)).ne'
  have h2 := (Real.sqrt_pos.2 (abs_pos.2 u0)).ne'
  have h3 := (Real.sqrt_pos.2 (abs_pos.2 v0)).ne'
  rw [e, Real.sqrt_mul (abs_nonneg a), Real.sqrt_mul (abs_nonneg u)]
  field_simp

end OSR.Toolkit
