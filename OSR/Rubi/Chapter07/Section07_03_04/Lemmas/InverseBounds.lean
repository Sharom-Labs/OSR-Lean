module

public import Mathlib.Basic.Real.Basic
import OSR.Core.Calculus
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # A number whose inverse lies strictly between -1 and 1 is neither 1 nor -1. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section07_03_04.ne_one_and_ne_neg_one_of_inv_bounds {y : ℝ} (h1 : -1 < y⁻¹) (h2 : y⁻¹ < 1) : y ≠ 1 ∧ y ≠ -1 :=
  ⟨fun h => by rw [h, inv_one] at h2; exact lt_irrefl _ h2,
   fun h => by rw [h] at h1; norm_num at h1⟩

end

end OSR.Rubi
