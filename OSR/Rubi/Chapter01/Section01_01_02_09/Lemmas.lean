module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OSR.Core.FractionalEntry

@[expose] public section
noncomputable section

/-! # Section 1.1.2.9: a power shifted by one half, as a root -/

namespace OSR.Rubi.Section01_01_02_09

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Rewriting `u^m / √v` as `u^(m+1/2) / (√u √v)`, for `u > 0`. -/
theorem rpow_add_half_div_sqrt_mul_sqrt {u v A m : ℝ} (hu : 0 < u) (hv : √v ≠ 0) (hA : A ≠ 0) :
    (√u * √v)⁻¹ * (u ^ (m + 2⁻¹) * A⁻¹) = u ^ m * (√v * A)⁻¹ := by
  rw [Real.rpow_add hu, show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have := Real.sqrt_ne_zero'.2 hu
  field_simp

end

end OSR.Rubi.Section01_01_02_09
