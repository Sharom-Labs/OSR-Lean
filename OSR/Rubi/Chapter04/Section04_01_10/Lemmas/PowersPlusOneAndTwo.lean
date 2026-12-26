module

public import Mathlib.Basic.Real.Basic
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Section 4.1.10: `z ^ (k + 1)` and `z ^ (k + 2)` as multiples of `z ^ k`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

theorem Section04_01_10.real_zpow_add_one_and_add_two (z : ℝ) (k : ℤ) (h : k < 0 → z ≠ 0) :
    z^(k+1)=z^k*z ∧ z^(k+2)=z^k*z^2 := by
  have h₁ := real_zpow_add_one_of_neg_imp_ne_zero h
  have h₂ := real_zpow_add_one_of_neg_imp_ne_zero (x:=z) (m:=k+1) (fun hi => h (by omega))
  refine ⟨h₁, ?_⟩
  rw [show k+2=k+1+1 by omega, h₂, h₁]
  ring

end

end OSR.Rubi
