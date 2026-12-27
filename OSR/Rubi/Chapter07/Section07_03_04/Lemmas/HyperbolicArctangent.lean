module

public import OSR.Core.Expr
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Section 7.3.4: a short name for the inverse hyperbolic tangent of an expression. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

abbrev Section07_03_04.hyperbolicArctangentExpression := Expr.app1 .arctanh

end

end OSR.Rubi
