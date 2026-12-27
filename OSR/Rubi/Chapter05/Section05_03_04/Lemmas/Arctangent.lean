module

public import OSR.Core.Expr
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Section 5.3.4: a short name for the inverse tangent of an expression. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

abbrev Section05_03_04.arctangentExpression := Expr.app1 .arctan

end

end OSR.Rubi
