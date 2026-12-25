module

public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Defs.Basic
import OSR.Core.FractionalEntry

@[expose] public section
noncomputable section

/-! # Section 1.1.3.3: where a product of two powers is defined -/

namespace OSR.Rubi.Section01_01_03_03

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `x^(n k)` is defined where `x^n` is, for an integer `k`. -/
theorem pow_defined_mul_int {x n : ℝ} (k : ℤ) (h : 0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n = j) :
    0 < x ∨ x ≠ 0 ∧ ∃ j : ℤ, n * k = j := by
  rcases h with h | ⟨h, j, rfl⟩
  exacts [Or.inl h, Or.inr ⟨h, j * k, by push_cast; ring⟩]

end

end OSR.Rubi.Section01_01_03_03
