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
inductive OMObj where
  | omv (name : String)
  | omi (value : Int)
  | oms (symbol : OMSymbol)
  | oma (head : OMSymbol) (args : List OMObj)
  /-- A binding `OMBIND(binder, [OMV ...], body)`. -/
  | ombind (binder : OMSymbol) (vars : List String) (body : OMObj)
  /-- An application of an object, `OMA(f, args)` with a non-symbol applicant.
  The v1 fragment uses it only for a residual integral `int(λx. H)(x)`, the
  form of the `calculus1#int` FMP. -/
  | omapp (f : OMObj) (args : List OMObj)
  deriving Repr, Inhabited

namespace OMObj

open Lean (Json) in
/-- The OpenMath 2.0 JSON encoding of an object. -/
@[no_expose] def toJson : OMObj → Json
  | .omv n => Json.mkObj [("kind", Json.str "OMV"), ("name", Json.str n)]
  | .omi z => Expr.omiJson z
  | .oms s => Expr.omsJson s
  | .oma h args => Expr.omaJson h (args.attach.map fun ⟨a, _⟩ => a.toJson)
  | .ombind b vs body => Json.mkObj [("kind", Json.str "OMBIND"), ("binder", Expr.omsJson b),
      ("variables", Json.arr (vs.map fun v => Json.mkObj
        [("kind", Json.str "OMV"), ("name", Json.str v)]).toArray),
      ("object", body.toJson)]
  | .omapp f args => Json.mkObj [("kind", Json.str "OMA"), ("applicant", f.toJson),
      ("arguments", Json.arr (args.attach.map fun ⟨a, _⟩ => a.toJson).toArray)]

/-- Symbols occurring in an object (heads and constants). -/
@[no_expose] def symbolsWithArity : OMObj → List (OMSymbol × Nat)
  | .omv _ | .omi _ => []
  | .oms s => [(s, 0)]
  | .oma h args => (h, args.length) :: (args.attach.flatMap fun ⟨a, _⟩ => a.symbolsWithArity)
  | .ombind b _ body => (b, 0) :: body.symbolsWithArity
  | .omapp f args => f.symbolsWithArity ++ (args.attach.flatMap fun ⟨a, _⟩ => a.symbolsWithArity)

end OMObj

namespace Expr

mutual
/-- The OpenMath object of an expression. -/
@[no_expose] def toOM : Expr → OMObj
  | .var n => .omv n
  | .int z => .omi z
  | .const c => .oms c.symbol
  | .app1 op a => .oma op.symbol [a.toOM]
  | .app2 op a b => .oma op.symbol [a.toOM, b.toOM]
  | .pow a b => .oma powerSymbol [a.toOM, b.toOM]
  | .nil => .oms ⟨"osr1", "nil"⟩
  | .cons a r => .oma ⟨"osr1", "cons"⟩ [a.toOM, r.toOM]
  | .head s as => .oma s (argsOM as)
  | .fn f as => .omapp (.omv f) (argsOM as)
  | .bind s x bs as =>
    .oma s ((argsOM bs).map (fun b => .ombind ⟨"fns1", "lambda"⟩ [x] b) ++ argsOM as)
/-- The objects of the elements of an argument list. -/
@[no_expose] def argsOM : Expr → List OMObj
  | .cons a r => a.toOM :: argsOM r
  | _ => []
end

/-- The OpenMath object of an expression in which some variables are holes
filled with objects (the residual integrals of a recursive rule).  Holes are
only filled outside binder heads (the generator never puts a hole inside
one). -/
@[no_expose] def toOMWith (hole : String → Option OMObj) : Expr → OMObj
  | .var n => (hole n).getD (.omv n)
  | .int z => .omi z
  | .const c => .oms c.symbol
  | .app1 op a => .oma op.symbol [a.toOMWith hole]
  | .app2 op a b => .oma op.symbol [a.toOMWith hole, b.toOMWith hole]
  | .pow a b => .oma powerSymbol [a.toOMWith hole, b.toOMWith hole]
  | e => e.toOM

end Expr

end OSR
