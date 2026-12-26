module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import OSR.Toolkit.HyperbolicSine

@[expose] public section
noncomputable section

/-! # Section 6.1.11: `a + b w ^ n` as `w ^ n` times the binomial `b + a w ^ (-n)`. -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem Section06_01_11.binomial_zpow_eq_mul_reversed_binomial_zpow {K : Type} [Field K] (a b w : K) (n p : ℤ) (hw : w ≠ 0) :
    (a + b * w ^ n) ^ p = w ^ (n * p) * (b + a * (w ^ n)⁻¹) ^ p := by
  rw [Toolkit.add_mul_zpow_eq_zpow_mul a b w n hw, mul_zpow, zpow_mul]

theorem Section06_01_11.reversed_binomial_ne_zero {K : Type} [Field K] (a b w : K) (n : ℤ) (hw : w ≠ 0)
    (h : a + b * w ^ n ≠ 0) : b + a * (w ^ n)⁻¹ ≠ 0 := by
  intro h0; apply h; rw [Toolkit.add_mul_zpow_eq_zpow_mul a b w n hw, h0, mul_zero]

end

end OSR.Rubi
