module

public import OSR.FractionalPower.Semantics

@[expose] public section
noncomputable section

/-! # Powers of the extension as exponentials, at a positive real base and off the branch cut. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus

/-- CMP 1 of `arith1#power` for the real extension, at a positive base. -/
theorem real_extension_pow_eq_exp_mul_log {u : ℝ} (hu : 0 < u) (p : ℝ) :
    FractionalPower.PowerExtension.real.pow u p = Real.exp (p * Real.log u) := by
  change u ^ p = _
  rw [Real.rpow_def_of_pos hu, mul_comm]

/-- CMP 1 of `arith1#power` for the complex extension, at a nonzero base
(with the principal logarithm). -/
theorem complex_extension_pow_eq_exp_mul_log {u : ℂ} (hu : u ≠ 0) (p : ℂ) :
    FractionalPower.PowerExtension.complex.pow u p = Complex.exp (p * Complex.log u) := by
  change u ^ p = _
  rw [Complex.cpow_def_of_ne_zero hu, mul_comm]

end

end OSR.Toolkit
