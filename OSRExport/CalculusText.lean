import OSR.Calculus
import OSR.Core.CalculusObject
import OSR.Export
import OSR.FractionalPower.PrincipalValues.CutConditions
import OSR.Registry
import OSRExport.StandardForm
import OSRText.Json

/-!
# The exported text of calculus rules

Rules, conformance cases, and reports of the calculus rule sets (`OSR.Calculus.CalculusRule`), without any audit.
`OSRExport/CalculusRuleSets.lean` uses it for the calculus set and `OSRExport/Integration.lean` for the sections of
the Integration set.
-/

open Lean Meta OSR OSR.Export

namespace OSRExport

def jsonString (s : String) : Json := Json.str s
def jsonStringArray (l : List String) : Json := Json.arr (l.map Json.str).toArray

/-- Step budget of the termination check and of the conformance cases. -/
def rewriteStepBudget : Nat := 64

/-- The bound variable of the seeds. -/
def boundVariableT : OSR.Expr := .var "t"

/-- A rule set of calculus rules (`OSR.Calculus.CalculusRule`). -/
structure CalculusRuleSet where
  /-- File and identifier prefix. -/
  name : String
  title : String
  catalog : List Calculus.CalculusCatalogEntry
  notMigrated : List (String × String)
  seeds : List (String × Calculus.CalculusTerm)
  /-- Report paragraph stating what the rules mean. -/
  statement : String
  /-- Report paragraph on the strategy, before the seed count. -/
  strategy : String

/-- The rules the reference engine applies: those proved over ℝ (the domain of
the conformance cases), in priority order. -/
def CalculusRuleSet.provedRealRules (cs : CalculusRuleSet) : List Calculus.CalculusRule :=
  (cs.catalog.filter fun e => (e.proofs.lookup .real).isSome).map (·.rule)

/-! ### Excluded points (`CalculusRule.excluded`) -/

/-- The condition that carries an excluded expression `e`: `osr1#away_from_zeros(λx. e)`, "the rule
claims nothing where `e` is `0`".  It is exported as a condition, not as a field of its own, so that
a consumer that does not know it cannot decide it, and so does not apply the rule. -/
def awayFromZerosSymbol : OpenMathSymbol := ⟨"osr1", "away_from_zeros"⟩

/-- The condition that carries an expression `e` of `CalculusRule.offCutReal`:
`osr1#off_cut_real(λx. e)`, "over ℝ the rule claims nothing near points where `e` is not positive, or
undefined". -/
def offCutRealSymbol : OpenMathSymbol := ⟨"osr1", "off_cut_real"⟩

/-- The same where the points left out are proved to contain no interval (`CalculusRule.OffCutThinReal`).
They need not be isolated. -/
def offCutRealThinSymbol : OpenMathSymbol := ⟨"osr1", "off_cut_real_thin"⟩

/-- The symbol of the real exclusions; `thin` if there is a proof that they contain no interval. -/
def offCutRealSymbolOf (thin : Bool) : OpenMathSymbol := if thin then offCutRealThinSymbol else offCutRealSymbol

/-- The same over ℂ: "the rule claims nothing near points where `e` is `0`, a negative real number, or undefined".  The
expressions are those of `CalculusRule.offCutComplex` and, with principal values, the varying bases in the integrand
(`CalculusRule.cutConditions`).  A rule can also have the condition itself, for a constant (`OSR.Heads.offCutComplex`). -/
abbrev offCutComplexSymbol : OpenMathSymbol := Heads.offCutComplexSymbol

/-- The conditions for the branch cuts that a rule leaves out over ℂ.  The v1 statement has no principal values, so there
they are only the ones that the rule lists. -/
def complexCutConditions (r : Calculus.CalculusRule) (principalValues : Bool) : List Condition :=
  if principalValues then r.cutConditions else r.offCutComplex.map (.offCutComplex · r.x)

/-- The symbols of an exported rule: its own, `osr1#away_from_zeros` if it leaves out points, and
`osr1#off_cut_real` (or `osr1#off_cut_real_thin`) and `osr1#off_cut_complex` if it leaves out branch
cuts, and `interval1#integer_interval` for the range of a sum. -/
def exportedSymbols (r : Calculus.CalculusRule) (thin : Bool) (principalValues := false) : List OpenMathSymbol :=
  (OSRExport.standardSymbols (r.symbols ++ (complexCutConditions r principalValues).flatMap Condition.symbols) ++ (if r.excluded.isEmpty then [] else [awayFromZerosSymbol]) ++
    if r.offCutReal.isEmpty then [] else [offCutRealSymbolOf thin]).eraseDups

/-- The entry of a symbol in the symbol table of a calculus set.  A reader rejects the whole file
if a rule uses a symbol the table lacks, so `osr1#away_from_zeros` has an entry too. -/
def symbolTableEntry? (s : OpenMathSymbol) : Option SymbolEntry :=
  if s == awayFromZerosSymbol then
    some { symbol := s, arity := 1, interpretations := [],
           fragment := "a condition: the function argument is defined and not 0 near the point" }
  else if s == offCutRealSymbol then
    some { symbol := s, arity := 1, interpretations := [],
           fragment := "a condition on the use over the real numbers: near the point the function \
             argument is defined and positive" }
  else if s == offCutRealThinSymbol then
    some { symbol := s, arity := 1, interpretations := [],
           fragment := "a condition on the use over the real numbers: near the point the function \
             argument is defined and positive; the points left out contain no interval, but they can \
             have accumulation points" }
  else if s == offCutComplexSymbol then
    some { symbol := s, arity := 1, interpretations := [],
           fragment := "a condition on the use over the complex numbers: near the point the function \
             argument is defined and neither 0 nor a negative real number; if the function is constant, this says \
             that the constant is off the cut" }
  else if s == OSRExport.integerIntervalSymbol then
    some { symbol := s, arity := 2, interpretations := [],
           fragment := "the range of a sum: the integers k with a ≤ k ≤ b, as in the FMP of the CD; b may be a \
             rational number that is not an integer, and there is no such k if b < a" }
  else Registry.lookup s

def offCutJson (r : Calculus.CalculusRule) (thin : Bool) (principalValues := false) : List Json :=
  let on (s : OpenMathSymbol) (e : OSR.Expr) := Expr.openMathApplicationJson s [(Calculus.lambdaOpenMathObject r.x e).toJson]
  r.offCutReal.map (on (offCutRealSymbolOf thin)) ++ (complexCutConditions r principalValues).map conditionJson

def awayFromZerosJson (x : String) (e : OSR.Expr) : Json :=
  Expr.openMathApplicationJson awayFromZerosSymbol [(Calculus.lambdaOpenMathObject x e).toJson]

/-- An expression for people, `c + d x` (precedence: 0 sum, 1 product, 2 power, 3 atom). -/
partial def expressionText (e : OSR.Expr) (prec : Nat := 0) : String :=
  let paren (p : Nat) (s : String) := if prec > p then s!"({s})" else s
  match e with
  | .var n => n
  | .int z => if z < 0 then paren 0 (toString z) else toString z
  | .const c => c.symbol.name
  | .app1 .neg a => paren 0 s!"-{expressionText a 1}"
  | .app1 o a => s!"{o.symbol.name}({expressionText a})"
  | .app2 .add a b => paren 0 s!"{expressionText a} + {expressionText b}"
  | .app2 .sub a b => paren 0 s!"{expressionText a} - {expressionText b 1}"
  | .app2 .mul a b => paren 1 s!"{expressionText a 1} {expressionText b 2}"
  | .app2 .div a b => paren 1 s!"{expressionText a 1}/{expressionText b 2}"
  | .app2 .root a b => s!"root({expressionText a}, {expressionText b})"
  | .pow a n => paren 2 s!"{expressionText a 3}^{expressionText n 3}"
  | .nil => ""
  | .cons a .nil => expressionText a
  | .cons a as => s!"{expressionText a}, {expressionText as}"
  | .head s as => s!"{s.name}({expressionText as})"
  | .fn f as => s!"{f}({expressionText as})"
  | .bind s x bs as => s!"{s.name}({x} ↦ {expressionText bs}; {expressionText as})"

/-- The finding of a rule with excluded points.  `scripts/status_inventory.py` shows the part up to
the semicolon next to the rule. -/
def excludedPointsFinding (r : Calculus.CalculusRule) : List String :=
  if r.excluded.isEmpty then [] else
    let cs := " and ".intercalate (r.excluded.map fun e => s!"{expressionText e} ≠ 0")
    [s!"excluded points: stated where {cs}; the rule claims nothing at the other points, and a proof \
      also shows that they are isolated."]

/-- The finding of a rule with branch cuts, for each domain in which it is proved.
`scripts/status_inventory.py` shows the part up to the semicolon next to the rule. -/
def branchCutFinding (r : Calculus.CalculusRule) (thin : Bool) : List String :=
  let re := " and ".intercalate (r.offCutReal.map fun e => s!"{expressionText e} > 0")
  let co := " and ".intercalate (r.offCutComplex.map fun e =>
    s!"{expressionText e} is not 0 or a negative real number")
  (if r.offCutReal.isEmpty then [] else
    [s!"branch cut over R: stated where {re}; the rule claims nothing at the other points, and " ++
      if thin then "a second theorem over ℝ shows that they contain no interval (they can have \
        accumulation points)."
      else "a proof over ℝ also shows that an interval is left whenever the integrand is defined on one."])
  ++ if r.offCutComplex.isEmpty then [] else
    [s!"branch cut over C: stated where {co}; the rule claims nothing at the other points, and a \
        proof over ℂ also shows that they contain no open region."]

def calculusRuleJson (b : BuildInfo) (e : Calculus.CalculusCatalogEntry) (vs : List Verification)
    (vjson : Verification → Json := verificationJson b "OSR.Calculus") (thin := false) (principalValues := false) : Json :=
  let r := e.rule
  Json.mkObj ([
    ("id", jsonString r.id),
    ("description", jsonString r.description),
    ("variables", Json.arr ((r.x :: (r.body.vars ++ r.point.vars ++
      r.result.vars.filter (· ∉ r.residualIntegralHoles) ++ (r.integrals.map (·.2.vars)).flatten ++
        (r.substs.map (·.2.vars)).flatten)).eraseDups.map
      openMathVariableJson).toArray),
    ("pattern", OSRExport.standardForm r.patternOpenMathObject.toJson),
    ("replacement", OSRExport.standardForm r.replacementOpenMathObject.toJson),
    ("conditions", OSRExport.standardForm (Json.arr (r.conditions.map conditionJson ++
      r.excluded.map (awayFromZerosJson r.x) ++ offCutJson r thin principalValues).toArray)),
    ("orientation", jsonString "forward"),
    ("applicability", jsonString "defined_pattern"),
    ("profiles", jsonStringArray ["default"]),
    ("priority", toJson r.priority),
    ("symbols", jsonStringArray ((exportedSymbols r thin principalValues).map OpenMathSymbol.uri)),
    ("provenance", provenanceJson r.provenance),
    ("verification", Json.arr (vs.map vjson).toArray),
    ("findings", jsonStringArray e.findings)] ++
    (match r.legacyId with | some l => [("legacy_id", jsonString l)] | none => []) ++
    (if r.independent.isEmpty then [] else
      [("independent", Json.arr (r.independent.map fun c =>
        Json.mkObj [("variable", jsonString c), ("of", jsonString r.x)]).toArray)]))

/-- The counts of a calculus report, ℝ then ℂ: proved, certified, unproved, counterexample,
unsupported, and proved but blocked by mapping assurance.  An entry counts once per domain and
kind. -/
def calculusStatusCounts (vss : List (List Verification)) : Array Nat := Id.run do
  let kinds : List (Verification → Bool) := [(·.status == .proved), (·.certified),
    (·.status == .unproved), (·.status == .counterexample), (·.status == .unsupported),
    fun v => v.status == .proved && !v.certified]
  let mut out := #[]
  for d in [Domain.real, Domain.complex] do
    for p in kinds do
      out := out.push (vss.filter fun vs => vs.any fun v => v.domain == d && p v).length
  return out

/-- A rule's row in the report's table. -/
def calculusReportRow (e : Calculus.CalculusCatalogEntry) (vs : List Verification) : String :=
  let cell (d : Domain) : String :=
    match vs.find? (·.domain == d) with
    | some v => if v.status == .proved then
        (if v.certified then "proved, certified" else s!"proved, not certified ({v.mappingAssurance.key} mapping)")
      else v.status.key
    | none => "—"
  s!"| `{e.rule.id}` | `{e.rule.legacyId.getD "—"}` | {cell .real} | {cell .complex} |"

/-- A rule's findings in the report (for a rule with findings). -/
def calculusFinding (e : Calculus.CalculusCatalogEntry) : String :=
  s!"### `{e.rule.id}`\n\n" ++ String.intercalate "\n" (e.findings.map ("- " ++ ·))

/-- The rule set file of a calculus set, with `ids`, `syms`, and `rules` as its arrays. -/
def calculusRuleSetJson (cs : CalculusRuleSet) (build : BuildInfo) (ids syms rules : Array Json) : Json :=
  Json.mkObj [
    ("osr_format", jsonString formatVersion),
    ("ruleset", jsonString cs.name),
    ("expression_encoding", Json.mkObj [
      ("standard", jsonString "OpenMath 2.0 JSON encoding (2019 revision, section 3.3)"),
      ("cdbase", jsonString OpenMathSymbol.cdbase)]),
    ("build", Json.mkObj [
      ("generator", jsonString "OpenSymbolicRules/Lean scripts/Export.lean"),
      ("lean_toolchain", jsonString build.leanToolchain),
      ("mathlib_revision", jsonString build.mathlibRevision),
      ("source_digest", jsonString s!"sha256:{build.sourceDigest}")]),
    ("symbols", Json.arr syms),
    ("profiles", Json.mkObj [("default", Json.mkObj [("rules", Json.arr ids)])]),
    ("rules", Json.arr rules)]

/-- The JSON report of a calculus set of `n` rules (`withFindings` of them with findings),
with the counts of `calculusStatusCounts` and `seeds` conformance cases. -/
def calculusReportJson (cs : CalculusRuleSet) (build : BuildInfo) (n withFindings : Nat) (c : Array Nat)
    (seeds : Nat) : Json :=
  let dom (o : Nat) := Json.mkObj [
    ("proved", toJson (c.getD (o) 0)),
    ("certified", toJson (c.getD (o + 1) 0)),
    ("unproved", toJson (c.getD (o + 2) 0)),
    ("counterexample", toJson (c.getD (o + 3) 0)),
    ("unsupported", toJson (c.getD (o + 4) 0)),
    ("blocked_by_mapping_assurance", toJson (c.getD (o + 5) 0))]
  Json.mkObj [
    ("osr_format", jsonString formatVersion),
    ("ruleset", jsonString cs.name),
    ("build", Json.mkObj [("lean_toolchain", jsonString build.leanToolchain),
      ("mathlib_revision", jsonString build.mathlibRevision),
      ("source_digest", jsonString s!"sha256:{build.sourceDigest}")]),
    ("metrics", Json.mkObj [
      ("rules_migrated", toJson n),
      ("rules_exported", toJson n),
      ("rules_not_migrated", toJson cs.notMigrated.length),
      ("rules_with_findings", toJson withFindings),
      ("real", dom 0), ("complex", dom 6),
      ("julia_execution", jsonString "not measured by the exporter; see OpenSymbolicRules.jl test/test_osr_v1.jl")]),
    ("not_migrated", Json.arr (cs.notMigrated.map fun (id, why) =>
      Json.mkObj [("legacy_id", jsonString id), ("reason", jsonString why)]).toArray),
    ("strategy", Json.mkObj [
      ("engine", jsonString "OSR.Calculus.rewriteWithFirstMatchingRule (root rewriting; proved sound: OSR.Calculus.apply?_sound)"),
      ("termination", Json.mkObj [("status", jsonString "proved"),
        ("theorem", jsonString "OSR.Calculus.rewriteWithFirstMatchingRule_eq_none_of_eq_some"),
        ("statement", jsonString "no rule applies to the result of a rule: normalization takes at most one step")]),
      ("seeds", toJson seeds)])]

/-- The Markdown report of a calculus set (`rows` from `calculusReportRow`, `findings` from
`calculusFinding`). -/
def calculusReportMarkdown (cs : CalculusRuleSet) (build : BuildInfo) (n : Nat) (c : Array Nat)
    (rows findings : List String) (seeds : Nat) : String :=
  let nm := String.intercalate "\n" (cs.notMigrated.map fun (id, why) => s!"| `{id}` | {why} |")
  s!"# {cs.title} verification report

Generated by `scripts/Export.lean`. Do not edit by hand.

- Lean toolchain: `{build.leanToolchain}`
- Mathlib revision: `{build.mathlibRevision}`
- Source digest: `sha256:{build.sourceDigest}`
- Accepted axioms: `propext`, `Classical.choice`, `Quot.sound`

{cs.statement}

## Metrics

| Metric | ℝ | ℂ |
|---|---|---|
| Rules migrated | {n} | {n} |
| Proved | {c.getD 0 0} | {c.getD 6 0} |
| Certified | {c.getD 1 0} | {c.getD 7 0} |
| Unproved | {c.getD 2 0} | {c.getD 8 0} |
| Counterexamples | {c.getD 3 0} | {c.getD 9 0} |
| Rules not migrated | {cs.notMigrated.length} | {cs.notMigrated.length} |

## Rules

| Rule | v0.1 identity | ℝ | ℂ |
|---|---|---|---|
" ++ String.intercalate "\n" rows ++ "

## Rules not migrated

| v0.1 identity | Reason |
|---|---|
" ++ nm ++ "

## Findings

" ++ String.intercalate "\n\n" findings ++ s!"

## Strategy

{cs.strategy} The {seeds} seeds below are the
conformance cases.
"

/-- A conformance case: the seed `t` and the result of the reference rewriter on it. -/
def calculusConformanceCaseJson (name : String) (t : Calculus.CalculusTerm) (res : Option (String × Calculus.CalculusTerm)) :
    Json :=
  Json.mkObj [
    ("id", jsonString s!"default/{name}"),
    ("profile", jsonString "default"),
    ("input", OSRExport.standardForm t.toOpenMath.toJson),
    ("expected", OSRExport.standardForm ((res.map (·.2)).getD t).toOpenMath.toJson),
    ("trace", Json.arr ((res.map fun (id, _) => #[jsonString id]).getD #[])),
    ("normal", toJson true)]

/-- The conformance file of a calculus set, with `cases` as its cases. -/
def calculusConformanceFileJson (cs : CalculusRuleSet) (build : BuildInfo) (cases : Array Json) : Json :=
  Json.mkObj [
    ("osr_format", jsonString formatVersion),
    ("suite", jsonString s!"{cs.name}.rewrite"),
    ("ruleset", jsonString s!"{cs.name}.osr.json"),
    ("source_digest", jsonString s!"sha256:{build.sourceDigest}"),
    ("semantics", Json.mkObj [
      ("domain", jsonString "real"),
      ("rules", jsonString "the rules of the profile certified over the reals, in priority order"),
      ("strategy", jsonString "outermost-leftmost: at each step, try the root (rules in order), then the arguments left to right; one rewrite per step"),
      ("matching", jsonString "syntactic; a pattern's bound variable matches the input's bound variable; integers compare by value"),
      ("conditions", jsonString "a conditional rule applies only when each of its conditions, with the match substituted, is closed (integers, +, -, *, /, unary minus, integer powers) and decided true by exact rational arithmetic; otherwise it is left alone"),
      ("fuel", toJson rewriteStepBudget),
      ("reference", jsonString "OSR.Calculus.rewriteWithFirstMatchingRule in OpenSymbolicRules/Lean (OSR/Calculus.lean)")]),
    ("cases", Json.arr cases)]

/-! ## Elements of a file

The text of a rule, a record, or a conformance case is written by itself, as `Json.pretty` would write it in the
whole file; `scripts/export_parts.py` puts it there. -/

/-- `j` as `Json.pretty` lays it out as an element of the array of a top-level key: at column 2, and before a
`,`, or, for the `last` element, a `]` and a `,` or `}`. -/
def renderElement (j : Json) (last := false) : String :=
  OSRText.renderAt "" 2 (if last then 2 else 1) (OSRText.constantApplicationsToSymbols j)

/-- The fields of a record of a part, as one text. -/
def joinFields (fields : List String) : MetaM String := do
  let some text := OSRText.joinFields? fields | throwError "a separator of the export's parts is in {fields.take 1}"
  return text

def recordSeparator : String := OSRText.recordSeparator.toString

end OSRExport
