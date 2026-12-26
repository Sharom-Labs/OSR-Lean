module

public import OSR.Core.Expr
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 4.1.4.2: the left factor of a product, or the expression itself. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two

def Section04_01_04_02.leftFactorOrSelfDuplicate : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

end

end OSR.Rubi
