module

import OSR.OMObject
import OSR.Trigonometry

public meta import OSR.Core.Expr -- shake: keep
public meta import OSR.Core.OMObject -- shake: keep
public meta import OSR.OMObject -- shake: keep
public meta import OSR.Semantics -- shake: keep
public meta import OSR.Trigonometry -- shake: keep

@[expose] public section

/-!
# OpenMath object tests

The decoder reads symbols only; objects outside the fragment are rejected.
-/

namespace OSRTest.OMObject

open OSR

private def t : OpenMathObject := .omv "t"
private def sinSym : OpenMathSymbol := ⟨"transc1", "sin"⟩

-- Round trip on every catalogue pattern and replacement.
#guard Trigonometry.catalog.all fun e =>
  decodeOpenMath e.rule.lhs.toOpenMath == some e.rule.lhs && decodeOpenMath e.rule.rhs.toOpenMath == some e.rule.rhs

-- Integer literals as second argument of a binary operation are not powers.
#guard decodeOpenMath (.oma ⟨"arith1", "times"⟩ [t, .omi 2]) == some (.app2 .mul (.var "t") (.int 2))
#guard decodeOpenMath (.oma powerSymbol [t, .omi 2]) == some (.pow (.var "t") (.int 2))

-- Exponents are expressions: negative literals and variables.
#guard decodeOpenMath (.oma powerSymbol [t, .omi (-1)]) == some (.pow (.var "t") (.int (-1)))
#guard decodeOpenMath (.oma powerSymbol [t, .omv "p"]) == some (.pow (.var "t") (.var "p"))

-- Rejected: wrong arity, unknown symbols.
#guard decodeOpenMath (.oma sinSym [t, t]) == none
#guard decodeOpenMath (.oma sinSym []) == none
#guard decodeOpenMath (.oma ⟨"arith1", "plus"⟩ [t]) == none
#guard decodeOpenMath (.oma ⟨"transc1", "sinh"⟩ [t]) == some (.app1 .sinh (.var "t"))
#guard decodeOpenMath (.oma ⟨"transc1", "arcsec"⟩ [t]) == none
#guard decodeOpenMath (.oma ⟨"transc1", "exp"⟩ [t]) == some (.app1 .exp (.var "t"))
#guard decodeOpenMath (.oms ⟨"nums1", "e"⟩) == none

-- The registry knows every symbol of the fragment at its arity.
#guard fragmentSymbols.all fun (s, n) => (Registry.lookup s).map (·.arity) == some n

end OSRTest.OMObject
