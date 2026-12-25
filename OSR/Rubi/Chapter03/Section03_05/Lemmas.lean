module

public import OSR.Interp
import OSR.Core.Calculus
import OSR.Toolkit.RubiProvenance
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 3.5: reading the exponent `n + 1` -/

namespace OSR.Rubi.Section03_05

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit
open OSR.Toolkit

theorem complex_intValue_add_one {z : ℂ} {k : ℤ} (h : intValue? z = some k) :
    intValue? (z+1) = some (k+1) := by
  apply (intValue?_eq_some_iff _ _).2
  rw [(intValue?_eq_some_iff _ _).1 h]
  push_cast
  rfl

end

end OSR.Rubi.Section03_05
