module

public import OSR.Core.Expr
public import OSR.Registry

@[expose] public section

/-!
# OSR expressions

A small, explicitly supported expression fragment.  Arity is enforced by the
constructors, and each operator is tied to exactly one OpenMath symbol.  The
same `Expr` value is used to state the Lean theorem (through `OSR.eval`) and
to produce the portable OpenMath JSON (through `Expr.toOpenMathJson` in `OSR.Core.Json`), so the
theorem and the export cannot drift apart.

Unsupported constructs are not representable.  Powers take an expression as
exponent, but are interpreted only where the exponent is an integer (and the
base nonzero if the exponent is negative), which avoids the totalization of
`rpow` and `cpow` and the branch choices of non-integer powers.

The data type and its syntactic functions are in `OSR.Core.Expr`, which needs no Mathlib.
-/
