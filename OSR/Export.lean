module

public import Lean.Data.Json.FromToJson.Basic
public import OSR.Core.Catalog
public import OSR.Core.Json
public import OSR.Core.Status
public import OSR.Semantics
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# OSR v1 interchange encoding

Pure rendering of rules, registry entries and verification records to JSON.
Facts that require the Lean environment (theorem types, axioms) are gathered
by `scripts/Export.lean` and passed in as `Verification` values.

Expressions use the normative OpenMath 2.0 JSON encoding (OpenMath 2.0,
revision 2019, §3.3).  Lean's `Json` objects are ordered by key, so
`Json.pretty`/`Json.compress` output is deterministic.
-/

namespace OSR.Export

open Lean (Json)
open OSR

def jsonString (s : String) : Json := Json.str s

open OSR.Export
def jsonStringArray (l : List String) : Json := Json.arr (l.map Json.str).toArray
def optionalStringField (k : String) (v : Option String) : List (String × Json) :=
  match v with
  | some s => [(k, Json.str s)]
  | none => []

/-- An OMV variable. -/
def openMathVariableJson (n : String) : Json := Json.mkObj [("kind", jsonString "OMV"), ("name", jsonString n)]

/-- A condition as an OpenMath application. -/
def conditionJson : Condition → Json
  | .ne a b => Expr.openMathApplicationJson ⟨"relation1", "neq"⟩ [a.toOpenMathJson, b.toOpenMathJson]
  | .gt a b => Expr.openMathApplicationJson ⟨"relation1", "gt"⟩ [a.toOpenMathJson, b.toOpenMathJson]
  | .eq a b => Expr.openMathApplicationJson ⟨"relation1", "eq"⟩ [a.toOpenMathJson, b.toOpenMathJson]
  | .int a => Expr.openMathApplicationJson ⟨"set1", "in"⟩ [a.toOpenMathJson, Expr.openMathSymbolJson ⟨"setname1", "Z"⟩]
  | .ge a b => Expr.openMathApplicationJson ⟨"relation1", "geq"⟩ [a.toOpenMathJson, b.toOpenMathJson]
  | .or c d => Expr.openMathApplicationJson ⟨"logic1", "or"⟩ [conditionJson c, conditionJson d]
  | .nint a => Expr.openMathApplicationJson ⟨"set1", "notin"⟩ [a.toOpenMathJson, Expr.openMathSymbolJson ⟨"setname1", "Z"⟩]
  | .rat a => Expr.openMathApplicationJson ⟨"set1", "in"⟩ [a.toOpenMathJson, Expr.openMathSymbolJson ⟨"setname1", "Q"⟩]
  | .nrat a => Expr.openMathApplicationJson ⟨"set1", "notin"⟩ [a.toOpenMathJson, Expr.openMathSymbolJson ⟨"setname1", "Q"⟩]
  | .defined a => Expr.openMathApplicationJson ⟨"osr1", "defined"⟩ [a.toOpenMathJson]
  -- a predicate head is encoded like a binder head (`Expr.bind`)
  | .pred s x bs as => (Expr.bind s x bs as).toOpenMathJson

/-- Provenance as JSON. -/
def provenanceJson (p : Provenance) : Json :=
  Json.mkObj [
    ("method", jsonString p.method.key),
    ("sources", Json.arr (p.sources.map fun s =>
      Json.mkObj ([("name", jsonString s.name), ("locator", jsonString s.locator)] ++
        optionalStringField "revision" s.revision ++ optionalStringField "license" s.license)).toArray)]

/-- A verification record as JSON. -/
def verificationJson (b : BuildInfo) (module : String) (v : Verification) : Json :=
  Json.mkObj ([
    ("domain", jsonString v.domain.key),
    ("carrier", Expr.openMathSymbolJson v.domain.carrier),
    ("status", jsonString v.status.key),
    ("certified", Json.bool v.certified),
    ("mapping_assurance", jsonString v.mappingAssurance.key),
    ("prover", jsonString "lean4"),
    ("lean_toolchain", jsonString b.leanToolchain),
    ("mathlib_revision", jsonString b.mathlibRevision),
    ("source_digest", jsonString s!"sha256:{b.sourceDigest}"),
    ("module", jsonString module),
    ("axioms", jsonStringArray (v.axioms.map toString))] ++
    optionalStringField "theorem" (v.theoremName.map toString) ++
    optionalStringField "statement" v.statement)

/-- A rule as JSON. -/
def ruleJson (b : BuildInfo) (module : String) (e : CatalogEntry) (vs : List Verification) : Json :=
  let r := e.rule
  Json.mkObj ([
    ("id", jsonString r.id),
    ("description", jsonString r.description),
    ("variables", Json.arr (r.vars.map openMathVariableJson).toArray),
    ("pattern", r.lhs.toOpenMathJson),
    ("replacement", r.rhs.toOpenMathJson),
    ("conditions", Json.arr (r.conditions.map conditionJson).toArray),
    ("orientation", jsonString "forward"),
    ("applicability", jsonString "defined_pattern"),
    ("profiles", jsonStringArray r.profiles),
    ("priority", Lean.toJson r.priority),
    ("symbols", jsonStringArray (r.symbols.map OpenMathSymbol.uri)),
    ("provenance", provenanceJson r.provenance),
    ("verification", Json.arr (vs.map (verificationJson b module)).toArray),
    ("findings", jsonStringArray e.findings)] ++
    optionalStringField "legacy_id" r.legacyId)

/-- A registry entry as JSON. -/
def symbolJson (e : SymbolEntry) : Json :=
  let cd := Registry.contentDictionaries.find? (·.cd == e.symbol.cd)
  Json.mkObj ([
    ("cd", jsonString e.symbol.cd),
    ("name", jsonString e.symbol.name),
    ("uri", jsonString e.symbol.uri),
    ("arity", Lean.toJson e.arity),
    ("fragment", jsonString e.fragment),
    ("interpretations", Json.arr (e.interpretations.map fun i =>
      Json.mkObj [
        ("domain", jsonString i.domain.key),
        ("lean", jsonString (toString i.leanConst)),
        ("assurance", jsonString i.assurance.key),
        ("definedness", jsonString i.definedness),
        ("justification", jsonString i.justification),
        ("obligations", Json.arr (i.obligations.map fun o =>
          Json.mkObj [("cmp", jsonString o.cmp), ("theorem", jsonString (toString o.theoremName)),
            ("note", jsonString o.note)]).toArray),
        ("unresolved", jsonStringArray i.unresolved)]).toArray)] ++
    match cd with
    | some c => [("cd_version", Lean.toJson c.version), ("cd_revision", Lean.toJson c.revision),
                 ("cd_date", jsonString c.date), ("cd_sha256", jsonString c.sha256)]
    | none => [])

/-- Profiles: rule ids of each profile, ordered by priority then catalogue order. -/
def profilesJson (entries : List CatalogEntry) : Json :=
  let names := (entries.map (·.rule.profiles)).flatten.eraseDups
  Json.mkObj (names.map fun p =>
    let rs := entries.filter (p ∈ ·.rule.profiles)
    let sorted := rs.mergeSort (fun e f => e.rule.priority ≤ f.rule.priority)
    (p, Json.mkObj [("rules", jsonStringArray (sorted.map (·.rule.id)))]))

/-- A complete rule-set document. -/
def rulesetJson (name : String) (b : BuildInfo) (module : String)
    (entries : List (CatalogEntry × List Verification)) : Json :=
  let syms := ((entries.map (·.1.rule.symbols)).flatten.eraseDups).filterMap Registry.lookup
  Json.mkObj [
    ("osr_format", jsonString formatVersion),
    ("ruleset", jsonString name),
    ("expression_encoding", Json.mkObj [
      ("standard", jsonString "OpenMath 2.0 JSON encoding (2019 revision, section 3.3)"),
      ("cdbase", jsonString OpenMathSymbol.cdbase)]),
    ("build", Json.mkObj [
      ("generator", jsonString "OpenSymbolicRules/Lean scripts/Export.lean"),
      ("lean_toolchain", jsonString b.leanToolchain),
      ("mathlib_revision", jsonString b.mathlibRevision),
      ("source_digest", jsonString s!"sha256:{b.sourceDigest}")]),
    ("symbols", Json.arr (syms.map symbolJson).toArray),
    ("profiles", profilesJson (entries.map (·.1))),
    ("rules", Json.arr (entries.map fun (e, vs) => ruleJson b module e vs).toArray)]

end OSR.Export
