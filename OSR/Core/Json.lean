module

public import OSR.Core.Expr
public import Lean.Data.Json.Basic

@[expose] public section

/-!
# Expressions in the OpenMath JSON encoding

No proof of a rule imports this module.
-/

namespace OSR.Expr

open Lean (Json) in
/-- An OpenMath symbol in the OpenMath 2.0 JSON encoding (§3.3.3). -/
def omsJson (s : OMSymbol) : Json :=
  Json.mkObj [("kind", Json.str "OMS"), ("cd", Json.str s.cd), ("name", Json.str s.name)]

open Lean (Json) in
/-- An integer in the OpenMath 2.0 JSON encoding (§3.3.5.1). -/
def omiJson (z : Int) : Json :=
  Json.mkObj [("kind", Json.str "OMI"), ("integer", Json.num (Lean.JsonNumber.fromInt z))]

open Lean (Json) in
/-- An application in the OpenMath 2.0 JSON encoding (§3.3.9). -/
def omaJson (s : OMSymbol) (args : List Json) : Json :=
  Json.mkObj [("kind", Json.str "OMA"), ("applicant", omsJson s), ("arguments", Json.arr args.toArray)]

open Lean (Json)

mutual
/-- The expression in the normative OpenMath 2.0 JSON encoding.  Rule
variables are encoded as `OMV`; their binding is given by the enclosing rule.
A function metavariable is an `OMA` with an `OMV` applicant; the functions a
`bind` head takes are `OMBIND(fns1#lambda, [x], body)` objects. -/
def toOMJson : Expr → Json
  | .var n => Json.mkObj [("kind", Json.str "OMV"), ("name", Json.str n)]
  | .int z => omiJson z
  | .const c => omsJson c.symbol
  | .app1 op a => omaJson op.symbol [a.toOMJson]
  | .app2 op a b => omaJson op.symbol [a.toOMJson, b.toOMJson]
  | .pow a e => omaJson powerSymbol [a.toOMJson, e.toOMJson]
  -- an argument list cell outside an argument position (never produced by
  -- the generator) is encoded with the reserved `osr1#nil` and `osr1#cons`
  | .nil => omsJson ⟨"osr1", "nil"⟩
  | .cons a r => omaJson ⟨"osr1", "cons"⟩ [a.toOMJson, r.toOMJson]
  | .head s as => omaJson s (argsJson as)
  | .fn f as => Json.mkObj [("kind", Json.str "OMA"),
      ("applicant", Json.mkObj [("kind", Json.str "OMV"), ("name", Json.str f)]),
      ("arguments", Json.arr (argsJson as).toArray)]
  | .bind s x bs as => omaJson s (
      (argsJson bs).map (fun b => Json.mkObj [("kind", Json.str "OMBIND"),
        ("binder", omsJson ⟨"fns1", "lambda"⟩),
        ("variables", Json.arr #[Json.mkObj [("kind", Json.str "OMV"), ("name", Json.str x)]]),
        ("object", b)]) ++ argsJson as)
/-- The encodings of the elements of an argument list. -/
def argsJson : Expr → List Json
  | .cons a b => a.toOMJson :: argsJson b
  | _ => []
end

end OSR.Expr
