module

public import OSR.Core.Expr
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Section 7.3.6: a short name for the exponential of an expression. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

abbrev Section07_03_06.exponentialExpression := Expr.app1 .exp

end

end OSR.Rubi
