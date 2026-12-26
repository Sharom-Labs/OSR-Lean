module

public import OSR.Core.Expr
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 5.1.5: the left factor of a product, or 1. -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

def Section05_01_05.leftFactorOrOne : Expr → Expr | .app2 .mul k _ => k | _ => .int 1

end

end OSR.Rubi
