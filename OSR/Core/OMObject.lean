module

public import Lean.Data.Json.Basic
public import OSR.Core.Expr
import OSR.Core.Json

@[expose] public section

/-!
# OpenMath objects of the fragment, and the objects of expressions
-/

namespace OSR

/-- The OpenMath objects of the OSR fragment: variables, integers, symbols, and
applications of a symbol. -/
inductive OpenMathObject where
  | omv (name : String)
  | omi (value : Int)
  | oms (symbol : OpenMathSymbol)
  | oma (head : OpenMathSymbol) (args : List OpenMathObject)
  /-- A binding `OMBIND(binder, [OMV ...], body)`. -/
  | ombind (binder : OpenMathSymbol) (vars : List String) (body : OpenMathObject)
  /-- An application of an object, `OMA(f, args)` with a non-symbol applicant.
  The v1 fragment uses it only for a residual integral `int(λx. H)(x)`, the
  form of the `calculus1#int` FMP. -/
  | omapp (f : OpenMathObject) (args : List OpenMathObject)
  deriving Repr, Inhabited

namespace OpenMathObject

open Lean (Json) in
/-- The OpenMath 2.0 JSON encoding of an object. -/
@[no_expose] def toJson : OpenMathObject → Json
  | .omv n => Json.mkObj [("kind", Json.str "OMV"), ("name", Json.str n)]
  | .omi z => Expr.openMathIntegerJson z
  | .oms s => Expr.openMathSymbolJson s
  | .oma h args => Expr.openMathApplicationJson h (args.attach.map fun ⟨a, _⟩ => a.toJson)
  | .ombind b vs body => Json.mkObj [("kind", Json.str "OMBIND"), ("binder", Expr.openMathSymbolJson b),
      ("variables", Json.arr (vs.map fun v => Json.mkObj
        [("kind", Json.str "OMV"), ("name", Json.str v)]).toArray),
      ("object", body.toJson)]
  | .omapp f args => Json.mkObj [("kind", Json.str "OMA"), ("applicant", f.toJson),
      ("arguments", Json.arr (args.attach.map fun ⟨a, _⟩ => a.toJson).toArray)]

/-- Symbols occurring in an object (heads and constants). -/
@[no_expose] def symbolsWithArity : OpenMathObject → List (OpenMathSymbol × Nat)
  | .omv _ | .omi _ => []
  | .oms s => [(s, 0)]
  | .oma h args => (h, args.length) :: (args.attach.flatMap fun ⟨a, _⟩ => a.symbolsWithArity)
  | .ombind b _ body => (b, 0) :: body.symbolsWithArity
  | .omapp f args => f.symbolsWithArity ++ (args.attach.flatMap fun ⟨a, _⟩ => a.symbolsWithArity)

end OpenMathObject

namespace Expr

mutual
/-- The OpenMath object of an expression. -/
@[no_expose] def toOpenMath : Expr → OpenMathObject
  | .var n => .omv n
  | .int z => .omi z
  | .const c => .oms c.symbol
  | .app1 op a => .oma op.symbol [a.toOpenMath]
  | .app2 op a b => .oma op.symbol [a.toOpenMath, b.toOpenMath]
  | .pow a b => .oma powerSymbol [a.toOpenMath, b.toOpenMath]
  | .nil => .oms ⟨"osr1", "nil"⟩
  | .cons a r => .oma ⟨"osr1", "cons"⟩ [a.toOpenMath, r.toOpenMath]
  | .head s as => .oma s (argumentsToOpenMath as)
  | .fn f as => .omapp (.omv f) (argumentsToOpenMath as)
  | .bind s x bs as =>
    .oma s ((argumentsToOpenMath bs).map (fun b => .ombind ⟨"fns1", "lambda"⟩ [x] b) ++ argumentsToOpenMath as)
/-- The objects of the elements of an argument list. -/
@[no_expose] def argumentsToOpenMath : Expr → List OpenMathObject
  | .cons a r => a.toOpenMath :: argumentsToOpenMath r
  | _ => []
end

/-- The OpenMath object of an expression in which some variables are holes
filled with objects (the residual integrals of a recursive rule).  Holes are
only filled outside binder heads (the generator never puts a hole inside
one). -/
@[no_expose] def toOpenMathWithHoles (hole : String → Option OpenMathObject) : Expr → OpenMathObject
  | .var n => (hole n).getD (.omv n)
  | .int z => .omi z
  | .const c => .oms c.symbol
  | .app1 op a => .oma op.symbol [a.toOpenMathWithHoles hole]
  | .app2 op a b => .oma op.symbol [a.toOpenMathWithHoles hole, b.toOpenMathWithHoles hole]
  | .pow a b => .oma powerSymbol [a.toOpenMathWithHoles hole, b.toOpenMathWithHoles hole]
  | e => e.toOpenMath

end Expr

end OSR
