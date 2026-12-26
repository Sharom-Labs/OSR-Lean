module

public import OSR.Interp
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 5.1.4: the integer that `(k + 1) - 1` stands for. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one

theorem Section05_01_04.real_intValue_add_one_sub_one (k : ℤ) : intValue? ((k:ℝ)+1 + -1) = some k :=
  (intValue?_eq_some_iff _ _).2 (by ring)

end

end OSR.Rubi
