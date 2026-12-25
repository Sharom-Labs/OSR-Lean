module

public import OSR.Interp
import OSR.Toolkit.RubiProvenance
import OSR.SymDeriv
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 1.1.3.6: sums and differences of integer exponents -/

namespace OSR.Rubi.Section01_01_03_06

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast

theorem real_intValue_add (m n : ℤ) : intValue? ((m:ℝ)+(n:ℝ)) = some (m+n) :=
  (intValue?_eq_some_iff _ _).2 (by push_cast; rfl)

theorem real_intValue_sub (m n : ℤ) : intValue? ((m:ℝ)+ -(n:ℝ)) = some (m-n) :=
  (intValue?_eq_some_iff _ _).2 (by push_cast; ring)

theorem real_intValue_sub_add_one (m n : ℤ) : intValue? ((m:ℝ)+ -(n:ℝ) + 1) = some (m-n+1) :=
  (intValue?_eq_some_iff _ _).2 (by push_cast; ring)

end

end OSR.Rubi.Section01_01_03_06
