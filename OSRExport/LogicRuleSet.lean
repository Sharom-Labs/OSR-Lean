import OSR.Logic
import OSRExport.CalculusText
import OSRExport.CatalogueAudit

/-!
# Logic: the Boolean rule set
-/

open Lean Meta OSR OSR.Export

namespace OSRExport

open OSRExport.Discovery (standardAxioms)

/-- Audit one Boolean rule: declaration, registry symbols, and a theorem of
type exactly `OSR.Logic.BooleanRule.Holds <decl>` with the standard axioms. -/
def auditLogicEntry (evalBRule : Name → MetaM Logic.BooleanRule) (e : Logic.LogicEntry) : MetaM Verification := do
  let r ← evalBRule e.ruleDecl
  unless r == e.rule do
    throwError "{e.rule.id}: catalogue rule differs from declaration {e.ruleDecl}"
  unless e.rule.rhs.vars.all (· ∈ e.rule.lhs.vars) do
    throwError "{e.rule.id}: replacement uses unbound variables"
  for s in e.rule.symbols do
    if (Registry.lookup s).isNone then
      throwError "{e.rule.id}: OpenMath symbol {s.uri} is not in the registry"
  let some info := (← getEnv).find? e.proof
    | throwError "{e.rule.id}: proof {e.proof} does not exist"
  unless info matches .thmInfo _ do
    throwError "{e.rule.id}: {e.proof} is not a theorem"
  let expected := mkApp (mkConst ``Logic.BooleanRule.Holds) (mkConst e.ruleDecl)
  unless info.type == expected do
    throwError "{e.rule.id}: {e.proof} has type{indentExpr info.type}\nexpected{indentExpr expected}"
  let axioms := (← collectAxioms e.proof).toList.mergeSort (·.toString ≤ ·.toString)
  let forbidden := axioms.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "{e.rule.id}: {e.proof} depends on forbidden axioms {forbidden}"
  let assurance := Registry.mappingAssurance e.rule.symbols .boolean
  return { domain := .boolean, status := .proved, theoremName := some e.proof,
           statement := some s!"OSR.Logic.BooleanRule.Holds {e.ruleDecl}", axioms,
           mappingAssurance := assurance, certified := assurance.certifiable }

def logicTerminationTheorems : List (String × Name × Name) := [
  ("default", ``Logic.defaultWeight, ``Logic.default_terminates),
  ("to_cnf", ``Logic.cnfWeight, ``Logic.cnf_terminates),
  ("to_dnf", ``Logic.dnfWeight, ``Logic.dnf_terminates)]

def auditLogicTermination (p : String) : MetaM Json := do
  let some (_, w, thm) := logicTerminationTheorems.find? (·.1 == p)
    | throwError "logic: profile {p} has no termination proof"
  let some info := (← getEnv).find? thm
    | throwError "logic/{p}: termination proof {thm} does not exist"
  let expected := mkApp2 (mkConst ``OSR.Logic.Terminates)
    (mkApp (mkConst ``Logic.profileRules) (mkStrLit p)) (mkConst w)
  unless info.type == expected do
    throwError "logic/{p}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
  let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
  unless (axioms.filter (· ∉ standardAxioms)).isEmpty do
    throwError "logic/{p}: {thm} depends on forbidden axioms"
  return Json.mkObj [
    ("status", jsonString "proved"), ("theorem", jsonString thm.toString),
    ("statement", jsonString s!"OSR.Logic.Terminates (OSR.Logic.profileRules \"{p}\") {w}"),
    ("weight", jsonString w.toString),
    ("axioms", Json.arr (axioms.map (jsonString ·.toString)).toArray)]

private def logicVariableP : Logic.BooleanExpression := .var "p"
private def logicVariableQ : Logic.BooleanExpression := .var "q"
private def logicVariableR : Logic.BooleanExpression := .var "r"

def logicExtraSeeds : List (String × Logic.BooleanExpression) := [
  ("nested.not_implies", .not (.bin .implies logicVariableP logicVariableQ)),
  ("nested.not_equivalent", .not (.bin .equivalent logicVariableP logicVariableQ)),
  ("nested.xor_self", .bin .xor logicVariableP logicVariableP),
  ("nested.nand_or", .bin .nand (.bin .or logicVariableP logicVariableQ) logicVariableR),
  ("nested.or_and", .bin .or logicVariableP (.bin .and logicVariableQ logicVariableR)),
  ("nested.and_or", .bin .and logicVariableP (.bin .or logicVariableQ logicVariableR)),
  ("nonlinear.or_not_other", .bin .or logicVariableP (.not logicVariableQ)),
  ("quantifier.not_forall_body", .not (.all "y" (.bin .and (.var "y") logicVariableQ))),
  ("quantifier.merge_forall", .bin .and (.all "y" (.bin .or (.var "y") logicVariableP))
    (.all "y" (.bin .or (.var "y") logicVariableQ))),
  ("quantifier.different_binders", .bin .and (.all "y" logicVariableP) (.all "z" logicVariableQ)),
  ("normal.atom", logicVariableP)]

def logicSeeds : List (String × Logic.BooleanExpression) :=
  Logic.catalog.map (fun e => (s!"pattern.{e.rule.id}", e.rule.lhs)) ++ logicExtraSeeds

def logicRuns : List (String × String × Logic.BooleanExpression × Logic.BooleanNormalization) :=
  Logic.profiles.flatMap fun p =>
    logicSeeds.map fun (name, e) => (p, name, e, Logic.normalize (Logic.profileRules p) rewriteStepBudget e)

def logicRuleJson (b : BuildInfo) (e : Logic.LogicEntry) (v : Verification) : Json :=
  let r := e.rule
  Json.mkObj ([
    ("id", jsonString r.id),
    ("description", jsonString r.description),
    ("variables", Json.arr (r.vars.map openMathVariableJson).toArray),
    ("pattern", r.lhs.toOpenMathJson),
    ("replacement", r.rhs.toOpenMathJson),
    ("conditions", Json.arr #[]),
    ("orientation", jsonString "forward"),
    ("applicability", jsonString "defined_pattern"),
    ("profiles", jsonStringArray r.profiles),
    ("priority", toJson r.priority),
    ("symbols", jsonStringArray (r.symbols.map OpenMathSymbol.uri)),
    ("provenance", provenanceJson r.provenance),
    ("verification", Json.arr #[verificationJson b "OSR.Logic" v]),
    ("findings", jsonStringArray e.findings)] ++
    (match r.legacyId with | some l => [("legacy_id", jsonString l)] | none => []) ++
    (if r.independent.isEmpty then [] else
      [("independent", Json.arr (r.independent.map fun (v, x) =>
        Json.mkObj [("variable", jsonString v), ("of", jsonString x)]).toArray)]))

def logicRulesetJson (b : BuildInfo) (audited : List (Logic.LogicEntry × Verification)) : Json :=
  let syms := (((audited.map (·.1.rule.symbols)).flatten ++ [Domain.boolean.carrier]).eraseDups).filterMap Registry.lookup
  Json.mkObj [
    ("osr_format", jsonString formatVersion),
    ("ruleset", jsonString "logic"),
    ("expression_encoding", Json.mkObj [
      ("standard", jsonString "OpenMath 2.0 JSON encoding (2019 revision, section 3.3)"),
      ("cdbase", jsonString OpenMathSymbol.cdbase)]),
    ("build", Json.mkObj [
      ("generator", jsonString "OpenSymbolicRules/Lean scripts/Export.lean"),
      ("lean_toolchain", jsonString b.leanToolchain),
      ("mathlib_revision", jsonString b.mathlibRevision),
      ("source_digest", jsonString s!"sha256:{b.sourceDigest}")]),
    ("symbols", Json.arr (syms.map symbolJson).toArray),
    ("profiles", Json.mkObj (Logic.profiles.map fun p =>
      (p, Json.mkObj [("rules", jsonStringArray ((Logic.profileRules p).map (·.id)))]))),
    ("rules", Json.arr (audited.map fun (e, v) => logicRuleJson b e v).toArray)]

def exportLogic (evalBRule : Name → MetaM Logic.BooleanRule) (outDir : String) (build : BuildInfo) : MetaM Nat := do
  let ids := Logic.catalog.map (·.rule.id)
  unless ids.eraseDups.length == ids.length do
    throwError "duplicate rule identifiers in the Logic catalogue"
  let stuck := logicRuns.filter (!·.2.2.2.normal)
  unless stuck.isEmpty do
    throwError "logic: profiles do not terminate within {rewriteStepBudget} steps: {stuck.map fun r => (r.1, r.2.1)}"
  let termination ← Logic.profiles.mapM fun p => return (p, ← auditLogicTermination p)
  let mut audited := []
  for e in Logic.catalog do
    audited := audited ++ [(e, ← auditLogicEntry evalBRule e)]
  IO.FS.writeFile (outDir ++ "/logic.osr.json") ((logicRulesetJson build audited).pretty ++ "\n")
  let proved := (audited.filter (·.2.status == .proved)).length
  let certified := (audited.filter (·.2.certified)).length
  let report := Json.mkObj [
    ("osr_format", jsonString formatVersion),
    ("ruleset", jsonString "logic"),
    ("build", Json.mkObj [("lean_toolchain", jsonString build.leanToolchain),
      ("mathlib_revision", jsonString build.mathlibRevision),
      ("source_digest", jsonString s!"sha256:{build.sourceDigest}")]),
    ("metrics", Json.mkObj [
      ("rules_migrated", toJson audited.length),
      ("rules_exported", toJson audited.length),
      ("rules_not_migrated", toJson Logic.unmigratedRules.length),
      ("rules_with_findings", toJson (audited.filter (!·.1.findings.isEmpty)).length),
      ("boolean", Json.mkObj [("proved", toJson proved), ("certified", toJson certified),
        ("unproved", toJson 0), ("counterexample", toJson 0), ("unsupported", toJson 0),
        ("blocked_by_mapping_assurance", toJson (proved - certified))]),
      ("julia_execution", jsonString "not measured by the exporter; see OpenSymbolicRules.jl test/test_osr_v1.jl")]),
    ("not_migrated", Json.arr (Logic.unmigratedRules.map fun (id, why) =>
      Json.mkObj [("legacy_id", jsonString id), ("reason", jsonString why)]).toArray),
    ("strategy", Json.mkObj [
      ("engine", jsonString "OSR.Logic.normalize (reference rewriter, proved sound: OSR.Logic.normalize_sound)"),
      ("fuel", toJson rewriteStepBudget),
      ("seeds", toJson logicSeeds.length),
      ("profiles", Json.mkObj (Logic.profiles.map fun p =>
        let runs := logicRuns.filter (·.1 == p)
        (p, Json.mkObj [
          ("rules", jsonStringArray ((Logic.profileRules p).map (·.id))),
          ("termination", (termination.lookup p).getD Json.null),
          ("terminates_on_seeds", toJson (runs.all (·.2.2.2.normal))),
          ("max_steps", toJson ((runs.map (·.2.2.2.trace.length)).foldl max 0))])))])]
  IO.FS.writeFile (outDir ++ "/logic.report.json") (report.pretty ++ "\n")
  let rows := audited.map fun (e, v) =>
    s!"| `{e.rule.id}` | `{e.rule.legacyId.getD "—"}` | {if v.certified then "proved, certified" else v.status.key} | `{e.proof}` |"
  let nm := String.intercalate "\n" (Logic.unmigratedRules.map fun (id, why) => s!"| `{id}` | {why} |")
  let profRows := Logic.profiles.map fun p =>
    let runs := logicRuns.filter (·.1 == p)
    let w := (logicTerminationTheorems.find? (·.1 == p)).map (·.2.1.toString) |>.getD "—"
    let t := (logicTerminationTheorems.find? (·.1 == p)).map (·.2.2.toString) |>.getD "—"
    s!"| `{p}` | {(Logic.profileRules p).length} | `{w}` | `{t}` | {(runs.map (·.2.2.2.trace.length)).foldl max 0} |"
  let md := s!"# Logic verification report

Generated by `scripts/Export.lean`. Do not edit by hand.

- Lean toolchain: `{build.leanToolchain}`
- Mathlib revision: `{build.mathlibRevision}`
- Source digest: `sha256:{build.sourceDigest}`
- Accepted axioms: `propext`, `Classical.choice`, `Quot.sound`

Rules are interpreted in the Boolean domain (carrier `setname2#Boolean`, Lean
`Bool`).  A rule is *certified* when its theorem `OSR.Logic.BooleanRule.Holds rule`
(both sides have the same truth value for every assignment) is proved with
accepted axioms only **and** every OpenMath symbol it uses has a `reviewed` or
`formally_related` mapping.

## Metrics

| Metric | 𝔹 |
|---|---|
| Rules migrated | {audited.length} |
| Proved | {proved} |
| Certified | {certified} |
| Rules not migrated | {Logic.unmigratedRules.length} |

## Rules

| Rule | v0.1 identity | 𝔹 | Theorem |
|---|---|---|---|
" ++ String.intercalate "\n" rows ++ s!"

## Rules not migrated

| v0.1 identity | Reason |
|---|---|
" ++ nm ++ s!"

## Strategy

Termination of every profile is proved with a weight (`OSR.Logic.BasicWeight`).
Each profile is also run on {logicSeeds.length} seeds with a budget of {rewriteStepBudget}
steps; these runs are the conformance cases.

| Profile | Rules | Weight | Theorem | Max steps |
|---|---|---|---|---|
" ++ String.intercalate "\n" profRows ++ "\n"
  IO.FS.writeFile (outDir ++ "/logic.report.md") md
  let cases := Json.mkObj [
    ("osr_format", jsonString formatVersion),
    ("suite", jsonString "logic.rewrite"),
    ("ruleset", jsonString "logic.osr.json"),
    ("source_digest", jsonString s!"sha256:{build.sourceDigest}"),
    ("semantics", Json.mkObj [
      ("domain", jsonString "boolean"),
      ("rules", jsonString "the rules of the profile, unconditional only, in priority order"),
      ("strategy", jsonString "outermost-leftmost: at each step, try the root (rules in order), then the arguments left to right; one rewrite per step"),
      ("matching", jsonString "syntactic; a pattern variable occurring twice matches equal subterms; input OMV are constants"),
      ("fuel", toJson rewriteStepBudget),
      ("reference", jsonString "OSR.Logic.normalize in OpenSymbolicRules/Lean (OSR/LogicCore.lean)")]),
    ("cases", Json.arr (logicRuns.map fun (p, name, e, n) =>
      Json.mkObj [
        ("id", jsonString s!"{p}/{name}"),
        ("profile", jsonString p),
        ("input", e.toOpenMathJson),
        ("expected", n.result.toOpenMathJson),
        ("trace", Json.arr (n.trace.map Json.str).toArray),
        ("normal", toJson n.normal)]).toArray)]
  IO.FS.writeFile (outDir ++ "/conformance/logic.cases.json") (cases.pretty ++ "\n")
  return audited.length

end OSRExport
