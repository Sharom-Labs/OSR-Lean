module

public import Mathlib.Basic.Real.Basic
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter01.Section01_01_03_06.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Section 1.1.3.6: `x ^ (n - 1) * x = x ^ n` for integers `n`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.Section01_01_03_06.real_intValue_add _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub_add_one

theorem Section01_01_03_06.zpow_sub_one_mul_self {x : ℝ} {n : ℤ} (hn : 0 < n ∨ x ≠ 0) :
    x^(n + -1) * x = x^n := by
  have h : n + -1 < 0 → x ≠ 0 := by rcases hn with h | h <;> grind
  simpa using (real_zpow_add_one_of_neg_imp_ne_zero (m := n + -1) h).symm

end

end OSR.Rubi
