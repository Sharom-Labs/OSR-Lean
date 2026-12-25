module

public import Mathlib.Analysis.Real.Sqrt
import OSR.Core.Calculus
import OSR.Toolkit.RubiProvenance

@[expose] public section
noncomputable section

/-! # Section 7.1: taking `d` out of `√(d + e x²)` -/

namespace OSR.Rubi.Section07_01

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- With `e = c^2 d` and `d ≥ 0`, `sqrt(d + e x^2) = sqrt d sqrt(1 + c^2 x^2)`. -/
theorem sqrt_add_mul_sq_eq_sqrt_mul_sqrt {c d e : ℝ} (hrel : e = c ^ 2 * d) (hd : 0 ≤ d) (w : ℝ) :
    Real.sqrt (d + e * w ^ 2) = Real.sqrt d * Real.sqrt (1 + c ^ 2 * w ^ 2) := by
  rw [← Real.sqrt_mul hd, hrel]
  congr 1
  ring

end

end OSR.Rubi.Section07_01
