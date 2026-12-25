import OSR.Algebra
import OSR.Calculus.Catalog
import OSR.FractionalPower.Entry
import OSR.HeadSemantics
import OSR.Logic
import OSR.Trigonometry
import OSRExport.CalculusText
import OSRExport.Discovery
import OSRExport.SettledHeads

/-!
# The catalogue rule sets, the registry, and what surrounds the Integration rules

Everything the export writes apart from the sections of the Integration set: the registry, the rule sets with a
catalogue (trigonometry, algebra, logic, calculus), the symbol table's entries, and the Integration files
without their rules.  `writeBase` audits and writes it as one part (`scripts/export_parts.py`).
-/

open Lean Meta OSR OSR.Export

namespace OSRExport

open Discovery (standardAxioms)

/-- Read the pinned Mathlib revision from `lake-manifest.json`. -/
def mathlibRevision : IO String := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile "lake-manifest.json")
  let pkgs ← IO.ofExcept <| json.getObjValAs? (Array Json) "packages"
  for p in pkgs do
    if (p.getObjValAs? String "name").toOption == some "mathlib" then
      return ← IO.ofExcept <| p.getObjValAs? String "rev"
  throw <| IO.userError "mathlib not found in lake-manifest.json"

/-- Audit one proof of one rule. -/
def auditProof (e : CatalogEntry) (d : Domain) (thm : Name) : MetaM Verification := do
  let some info := (← getEnv).find? thm
    | throwError "{e.rule.id}: proof {thm} does not exist"
  unless info matches .thmInfo _ do
    throwError "{e.rule.id}: {thm} is not a theorem"
  let domainConst := match d with
    | .real => ``OSR.Domain.real
    | .complex => ``OSR.Domain.complex
    | .boolean => ``OSR.Domain.boolean
  let expected := mkApp2 (mkConst ``OSR.Rule.Holds) (mkConst e.ruleDecl) (mkConst domainConst)
  unless info.type == expected do
    throwError "{e.rule.id}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
  let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
  let forbidden := axioms.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "{e.rule.id}: {thm} depends on forbidden axioms {forbidden}"
  let assurance := Registry.mappingAssurance e.rule.symbols d
  return { domain := d, status := .proved, theoremName := some thm,
           statement := some s!"OSR.Rule.Holds {e.ruleDecl} {domainConst}",
           axioms, mappingAssurance := assurance, certified := assurance.certifiable }

/-- Audit one catalogue entry and return its verification records. -/
def auditEntry (evalRule : Name → MetaM Rule) (e : CatalogEntry) : MetaM (List Verification) := do
  let r ← evalRule e.ruleDecl
  unless r == e.rule do
    throwError "{e.rule.id}: catalogue rule differs from declaration {e.ruleDecl}"
  let problems := e.rule.wellFormed
  unless problems.isEmpty do
    throwError "{e.rule.id}: ill-formed rule: {problems}"
  for s in e.rule.symbols do
    if (Registry.lookup s).isNone then
      throwError "{e.rule.id}: OpenMath symbol {s.uri} is not in the registry"
  let mut out := []
  for d in [Domain.real, Domain.complex] do
    match e.proofs.lookup d with
    | some thm => out := out ++ [← auditProof e d thm]
    | none =>
      let status := openStatus (e.unproved.contains d) (Registry.mappingAssurance e.rule.symbols d)
      out := out ++ [{ domain := d, status, theoremName := none, statement := none, axioms := [],
                       mappingAssurance := Registry.mappingAssurance e.rule.symbols d,
                       certified := false }]
  return out

/-- Check that an obligation names a theorem with the standard axioms. -/
def auditObligation (o : Obligation) : MetaM Unit := do
  let some info := (← getEnv).find? o.theoremName
    | throwError "registry: obligation {o.theoremName} does not exist"
  unless info matches .thmInfo _ do
    throwError "registry: obligation {o.theoremName} is not a theorem"
  let forbidden := (← collectAxioms o.theoremName).toList.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "registry: obligation {o.theoremName} depends on {forbidden}"

/-- Check the registry: unique entries, existing Lean constants and obligations. -/
def auditRegistry : MetaM Unit := do
  let env ← getEnv
  for e in Registry.entries do
    if (Registry.entries.filter (·.symbol == e.symbol)).length != 1 then
      throwError "registry: duplicate entry for {e.symbol.uri}"
    -- `osr1` holds this project's own symbols; its entries state their meaning, and there is no
    -- OpenMath dictionary to pin.
    if e.symbol.cd != "osr1" && (Registry.cds.find? (·.cd == e.symbol.cd)).isNone then
      throwError "registry: CD {e.symbol.cd} is not pinned"
    for i in e.interpretations do
      unless env.contains i.leanConst do
        throwError "registry: {i.leanConst} does not exist"
      i.obligations.forM auditObligation
      if i.assurance == .formallyRelated && i.obligations.isEmpty then
        throwError "registry: {e.symbol.uri} ({i.domain.key}) is formally_related without obligations"

/-- Count of verification records satisfying `p` in domain `d`. -/
def countIn (audited : List (CatalogEntry × List Verification)) (d : Domain)
    (p : Verification → Bool) : Nat :=
  (audited.filter fun (_, vs) => vs.any fun v => v.domain == d && p v).length

/-! ## Rule sets -/

/-- Everything the exporter needs to know about one rule set. -/
structure RuleSet where
  /-- File and identifier prefix, e.g. `trigonometry`. -/
  name : String
  title : String
  /-- The Lean module defining the rules. -/
  module : String
  catalog : List CatalogEntry
  profiles : List String
  /-- The `profileRules` declaration (its value must be `profileRules`). -/
  profileRulesDecl : Name
  profileRules : String → List Rule
  /-- Per profile: weight declaration and termination theorem. -/
  termination : List (String × Name × Name)
  /-- Inputs beyond the rule patterns: nested redexes, contexts and literals. -/
  extraSeeds : List (String × OSR.Expr)
  /-- v0.1 rules outside the fragment: legacy identifier and reason. -/
  notMigrated : List (String × String) := []

private def tv : OSR.Expr := .var "t"
private def uv : OSR.Expr := .var "u"
private def vv : OSR.Expr := .var "v"

def trigonometry : RuleSet where
  name := "trigonometry"
  title := "Trigonometry"
  module := "OSR.Trigonometry"
  catalog := Trigonometry.catalog
  profiles := Trigonometry.profiles
  profileRulesDecl := ``Trigonometry.profileRules
  profileRules := Trigonometry.profileRules
  termination := [
    ("default", ``Trigonometry.defaultWeight, ``Trigonometry.default_terminates),
    ("product_to_sum", ``Trigonometry.productToSumWeight,
      ``Trigonometry.productToSum_terminates),
    ("power_reduction", ``Trigonometry.powerReductionWeight,
      ``Trigonometry.powerReduction_terminates),
    ("sum_to_product", ``Trigonometry.sumToProductWeight,
      ``Trigonometry.sumToProduct_terminates)]
  extraSeeds := [
    ("nested.pythagorean_in_product",
      .app2 .mul (.int 2) (.app2 .add (.pow (.app1 .sin tv) (.int 2)) (.pow (.app1 .cos tv) (.int 2)))),
    ("nested.pythagorean_of_sum",
      .app2 .add (.pow (.app1 .sin (.app2 .add tv uv)) (.int 2))
        (.pow (.app1 .cos (.app2 .add tv uv)) (.int 2))),
    ("nested.sin_of_double_sum", .app1 .sin (.app2 .add (.app2 .mul (.int 2) tv) uv)),
    ("nested.tan_arctan_inside_sin", .app1 .sin (.app1 .tan (.app1 .arctan tv))),
    ("literal.cube_is_not_square",
      .app2 .add (.pow (.app1 .sin tv) (.int 3)) (.pow (.app1 .cos tv) (.int 3))),
    ("literal.three_is_not_two", .app1 .sin (.app2 .mul (.int 3) tv)),
    ("nonlinear.sin_add_sin_same", .app2 .add (.app1 .sin tv) (.app1 .sin tv)),
    ("normal.atom", tv)]

def algebra : RuleSet where
  name := "algebra"
  title := "Algebra"
  module := "OSR.Algebra"
  catalog := Algebra.catalog
  profiles := Algebra.profiles
  profileRulesDecl := ``Algebra.profileRules
  profileRules := Algebra.profileRules
  termination := [
    ("default", ``Algebra.defaultWeight, ``Algebra.default_terminates),
    ("factor_polynomials", ``Algebra.factorWeight, ``Algebra.factor_terminates)]
  extraSeeds := [
    ("nested.identities", .app2 .mul (.int 1) (.app2 .add tv (.app2 .mul uv (.int 0)))),
    ("nested.distribute_twice",
      .app2 .mul tv (.app2 .add uv (.app2 .mul vv (.app2 .add tv (.int 1))))),
    ("nested.factor_inside_sum",
      .app2 .add (.app2 .add (.app2 .mul tv uv) (.app2 .mul tv vv)) (.int 0)),
    ("conditional.ln_mul_not_applied", .app1 .ln (.app2 .mul tv uv)),
    ("conditional.exp_ln_not_applied", .app1 .exp (.app1 .ln tv)),
    ("literal.two_is_not_one", .app2 .mul tv (.int 2)),
    ("nonlinear.factor_needs_same_factor",
      .app2 .add (.app2 .mul tv uv) (.app2 .mul uv vv)),
    ("normal.atom", tv)]
  notMigrated := Algebra.notMigrated

def ruleSets : List RuleSet := [trigonometry, algebra]

/-- Separate metrics; deliberately no combined percentage. -/
def metricsJson (rs : RuleSet) (audited : List (CatalogEntry × List Verification)) : Json :=
  let perDomain (d : Domain) := Json.mkObj [
    ("proved", toJson (countIn audited d (·.status == .proved))),
    ("certified", toJson (countIn audited d (·.certified))),
    ("unproved", toJson (countIn audited d (·.status == .unproved))),
    ("counterexample", toJson (countIn audited d (·.status == .counterexample))),
    ("unsupported", toJson (countIn audited d (·.status == .unsupported))),
    ("blocked_by_mapping_assurance",
      toJson (countIn audited d fun v => v.status == .proved && !v.certified))]
  Json.mkObj [
    ("rules_migrated", toJson audited.length),
    ("rules_exported", toJson audited.length),
    ("rules_not_migrated", toJson rs.notMigrated.length),
    ("rules_with_findings", toJson (audited.filter (!·.1.findings.isEmpty)).length),
    ("real", perDomain .real),
    ("complex", perDomain .complex),
    ("julia_execution", Json.str "not measured by the exporter; see OpenSymbolicRules.jl test/test_osr_v1.jl")]

private def cell (vs : List Verification) (d : Domain) : String :=
  match vs.find? (·.domain == d) with
  | some v =>
    let c := if v.certified then "certified" else s!"not certified ({v.mappingAssurance.key} mapping)"
    if v.status == .proved then s!"proved, {c}" else v.status.key
  | none => "—"

/-- Human-readable verification report. -/
def reportMarkdown (rs : RuleSet) (b : BuildInfo)
    (audited : List (CatalogEntry × List Verification)) : String :=
  let header := s!"# {rs.title} verification report

Generated by `scripts/Export.lean`. Do not edit by hand.

- Lean toolchain: `{b.leanToolchain}`
- Mathlib revision: `{b.mathlibRevision}`
- Source digest: `sha256:{b.sourceDigest}`
- Accepted axioms: `propext`, `Classical.choice`, `Quot.sound`

A rule is *certified* in a domain when its theorem `Rule.Holds rule domain`
is proved with accepted axioms only **and** every OpenMath symbol it uses has
a `reviewed` or `formally_related` mapping in that domain.

## Metrics

| Metric | ℝ | ℂ |
|---|---|---|
| Rules migrated | {audited.length} | {audited.length} |
| Proved | {countIn audited .real (·.status == .proved)} | {countIn audited .complex (·.status == .proved)} |
| Certified | {countIn audited .real (·.certified)} | {countIn audited .complex (·.certified)} |
| Proved but blocked by mapping assurance | {countIn audited .real fun v => v.status == .proved && !v.certified} | {countIn audited .complex fun v => v.status == .proved && !v.certified} |
| Unproved | {countIn audited .real (·.status == .unproved)} | {countIn audited .complex (·.status == .unproved)} |
| Unsupported | {countIn audited .real (·.status == .unsupported)} | {countIn audited .complex (·.status == .unsupported)} |
| Counterexamples | {countIn audited .real (·.status == .counterexample)} | {countIn audited .complex (·.status == .counterexample)} |

Julia execution is tested separately (OpenSymbolicRules.jl, `test/test_osr_v1.jl`)
and is not part of these figures.

## Rules

| Rule | v0.1 identity | ℝ | ℂ | Real theorem |
|---|---|---|---|---|
"
  let rows := audited.map fun (e, vs) =>
    let thm := (vs.find? (·.domain == .real)).bind (·.theoremName) |>.map toString |>.getD "—"
    s!"| `{e.rule.id}` | `{e.rule.legacyId.getD "—"}` | {cell vs .real} | {cell vs .complex} | `{thm}` |"
  let findings := audited.filter (!·.1.findings.isEmpty) |>.map fun (e, _) =>
    s!"### `{e.rule.id}`\n\n" ++ String.intercalate "\n" (e.findings.map ("- " ++ ·))
  let notMigrated :=
    if rs.notMigrated.isEmpty then ""
    else "\n## Rules not migrated\n\n| v0.1 identity | Reason |\n|---|---|\n" ++
      String.intercalate "\n" (rs.notMigrated.map fun (id, why) => s!"| `{id}` | {why} |") ++ "\n"
  header ++ String.intercalate "\n" rows ++ "\n" ++ notMigrated ++ "\n## Findings\n\n" ++
    String.intercalate "\n\n" findings ++ "\n"

/-! ## Strategy analysis and conformance cases -/

/-- Seeds of the termination check: every catalogue pattern, plus the extra seeds. -/
def RuleSet.seeds (rs : RuleSet) : List (String × OSR.Expr) :=
  rs.catalog.map (fun e => (s!"pattern.{e.rule.id}", e.rule.lhs)) ++ rs.extraSeeds

/-- One normalization per profile and seed. -/
def RuleSet.runs (rs : RuleSet) : List (String × String × OSR.Expr × Normalization) :=
  rs.profiles.flatMap fun p =>
    rs.seeds.map fun (name, e) => (p, name, e, normalize (rs.profileRules p) fuel e)

/-- Check that a profile's termination theorem has type exactly
`OSR.Terminates (<profileRules> p) weight` and depends only on the standard
axioms.  Returns the JSON record. -/
def auditTermination (rs : RuleSet) (p : String) : MetaM Json := do
  let some (_, w, thm) := rs.termination.find? (·.1 == p)
    | throwError "{rs.name}: profile {p} has no termination proof"
  let some info := (← getEnv).find? thm
    | throwError "{rs.name}/{p}: termination proof {thm} does not exist"
  unless info matches .thmInfo _ do
    throwError "{rs.name}/{p}: {thm} is not a theorem"
  let expected := mkApp2 (mkConst ``OSR.Terminates)
    (mkApp (mkConst rs.profileRulesDecl) (mkStrLit p)) (mkConst w)
  unless info.type == expected do
    throwError "{rs.name}/{p}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
  let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
  let forbidden := axioms.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "{rs.name}/{p}: {thm} depends on forbidden axioms {forbidden}"
  return Json.mkObj [
    ("status", Json.str "proved"),
    ("theorem", Json.str thm.toString),
    ("statement", Json.str s!"OSR.Terminates ({rs.profileRulesDecl} \"{p}\") {w}"),
    ("weight", Json.str w.toString),
    ("axioms", Json.arr (axioms.map (Json.str ·.toString)).toArray)]

def strategyJson (rs : RuleSet) (termination : List (String × Json)) : Json :=
  Json.mkObj [
    ("engine", Json.str "OSR.normalize (reference rewriter, proved sound: OSR.normalize_sound)"),
    ("fuel", toJson fuel),
    ("seeds", toJson rs.seeds.length),
    ("profiles", Json.mkObj (rs.profiles.map fun p =>
      let runs := rs.runs.filter (·.1 == p)
      (p, Json.mkObj [
        ("rules", Json.arr ((rs.profileRules p).map (Json.str ·.id)).toArray),
        ("termination", (termination.lookup p).getD Json.null),
        ("terminates_on_seeds", toJson (runs.all (·.2.2.2.normal))),
        ("max_steps", toJson ((runs.map (·.2.2.2.trace.length)).foldl max 0))])))]

def conformanceJson (rs : RuleSet) (b : BuildInfo) : Json :=
  Json.mkObj [
    ("osr_format", Json.str formatVersion),
    ("suite", Json.str s!"{rs.name}.rewrite"),
    ("ruleset", Json.str s!"{rs.name}.osr.json"),
    ("source_digest", Json.str s!"sha256:{b.sourceDigest}"),
    ("semantics", Json.mkObj [
      ("domain", Json.str "real"),
      ("rules", Json.str "the rules of the profile, unconditional only, in priority order"),
      ("strategy", Json.str "outermost-leftmost: at each step, try the root (rules in order), then the arguments left to right; one rewrite per step"),
      ("matching", Json.str "syntactic; a pattern variable occurring twice matches equal subterms; integers compare by value; input OMV are constants"),
      ("fuel", toJson fuel),
      ("reference", Json.str "OSR.normalize in OpenSymbolicRules/Lean (OSR/Rewrite.lean)")]),
    ("cases", Json.arr (rs.runs.map fun (p, name, e, n) =>
      Json.mkObj [
        ("id", Json.str s!"{p}/{name}"),
        ("profile", Json.str p),
        ("input", e.toOMJson),
        ("expected", n.result.toOMJson),
        ("trace", Json.arr (n.trace.map Json.str).toArray),
        ("normal", toJson n.normal)]).toArray)]

def strategyMarkdown (rs : RuleSet) : String :=
  let rows := rs.profiles.map fun p =>
    let runs := rs.runs.filter (·.1 == p)
    let ok := runs.all (·.2.2.2.normal)
    let maxSteps := (runs.map (·.2.2.2.trace.length)).foldl max 0
    s!"| `{p}` | {(rs.profileRules p).length} | {if ok then "yes" else "**no**"} | {maxSteps} |"
  let proofRows := rs.termination.map fun (p, w, thm) => s!"| `{p}` | `{w}` | `{thm}` |"
  s!"## Strategy

Termination of every profile is proved: each profile has a weight, a strictly
monotone interpretation of the operators into ℕ, under which all its rules
decrease, so the reference rewriter (`OSR.normalize`, proved sound) reaches a
normal form within the weight of its input (`OSR.Terminates`).

| Profile | Weight | Theorem |
|---|---|---|
" ++ String.intercalate "\n" proofRows ++ s!"

Each profile is also run on {rs.seeds.length} seeds (every catalogue pattern plus
nested inputs) with a budget of {fuel} steps; these runs are the conformance
cases.

| Profile | Rules | Normal form on every seed | Max steps |
|---|---|---|---|
" ++ String.intercalate "\n" rows ++ "\n"

/-- Audit one rule set and write its rule set, report and conformance cases. -/
def exportRuleSet (evalRule : Name → MetaM Rule) (outDir : String) (build : BuildInfo) (rs : RuleSet) : MetaM Nat := do
  let ids := rs.catalog.map (·.rule.id)
  unless ids.eraseDups.length == ids.length do
    throwError "duplicate rule identifiers in the {rs.title} catalogue"
  unless ids.all (·.startsWith s!"{rs.name}.") do
    throwError "{rs.title}: every rule identifier must start with {rs.name}."
  let stuck := rs.runs.filter (!·.2.2.2.normal)
  unless stuck.isEmpty do
    throwError "{rs.name}: profiles do not terminate within {fuel} steps: {stuck.map fun r => (r.1, r.2.1)}"
  let termination ← rs.profiles.mapM fun p => return (p, ← auditTermination rs p)
  let mut audited := []
  for e in rs.catalog do
    audited := audited ++ [(e, ← auditEntry evalRule e)]
  let doc := rulesetJson rs.name build rs.module audited
  IO.FS.writeFile (outDir ++ s!"/{rs.name}.osr.json") (doc.pretty ++ "\n")
  let report := Json.mkObj [
    ("osr_format", Json.str formatVersion),
    ("ruleset", Json.str rs.name),
    ("build", Json.mkObj [("lean_toolchain", Json.str build.leanToolchain),
      ("mathlib_revision", Json.str build.mathlibRevision),
      ("source_digest", Json.str s!"sha256:{build.sourceDigest}")]),
    ("metrics", metricsJson rs audited),
    ("not_migrated", Json.arr (rs.notMigrated.map fun (id, why) =>
      Json.mkObj [("legacy_id", Json.str id), ("reason", Json.str why)]).toArray),
    ("strategy", strategyJson rs termination)]
  IO.FS.writeFile (outDir ++ s!"/{rs.name}.report.json") (report.pretty ++ "\n")
  IO.FS.writeFile (outDir ++ s!"/{rs.name}.report.md")
    (reportMarkdown rs build audited ++ "\n" ++ strategyMarkdown rs)
  IO.FS.writeFile (outDir ++ s!"/conformance/{rs.name}.cases.json")
    ((conformanceJson rs build).pretty ++ "\n")
  return audited.length

/-! ## Logic: the Boolean rule set -/

/-- Audit one Boolean rule: declaration, registry symbols, and a theorem of
type exactly `OSR.Logic.BRule.Holds <decl>` with the standard axioms. -/
def auditLogicEntry (evalBRule : Name → MetaM Logic.BRule) (e : Logic.LogicEntry) : MetaM Verification := do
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
  let expected := mkApp (mkConst ``OSR.Logic.BRule.Holds) (mkConst e.ruleDecl)
  unless info.type == expected do
    throwError "{e.rule.id}: {e.proof} has type{indentExpr info.type}\nexpected{indentExpr expected}"
  let axioms := (← collectAxioms e.proof).toList.mergeSort (·.toString ≤ ·.toString)
  let forbidden := axioms.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "{e.rule.id}: {e.proof} depends on forbidden axioms {forbidden}"
  let assurance := Registry.mappingAssurance e.rule.symbols .boolean
  return { domain := .boolean, status := .proved, theoremName := some e.proof,
           statement := some s!"OSR.Logic.BRule.Holds {e.ruleDecl}", axioms,
           mappingAssurance := assurance, certified := assurance.certifiable }

def logicTermination : List (String × Name × Name) := [
  ("default", ``Logic.defaultWeight, ``Logic.default_terminates),
  ("to_cnf", ``Logic.cnfWeight, ``Logic.cnf_terminates),
  ("to_dnf", ``Logic.dnfWeight, ``Logic.dnf_terminates)]

def auditLogicTermination (p : String) : MetaM Json := do
  let some (_, w, thm) := logicTermination.find? (·.1 == p)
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
    ("status", jstr "proved"), ("theorem", jstr thm.toString),
    ("statement", jstr s!"OSR.Logic.Terminates (OSR.Logic.profileRules \"{p}\") {w}"),
    ("weight", jstr w.toString),
    ("axioms", Json.arr (axioms.map (jstr ·.toString)).toArray)]

private def logicP : Logic.BExpr := .var "p"
private def logicQ : Logic.BExpr := .var "q"
private def logicR : Logic.BExpr := .var "r"

def logicExtraSeeds : List (String × Logic.BExpr) := [
  ("nested.not_implies", .not (.bin .implies logicP logicQ)),
  ("nested.not_equivalent", .not (.bin .equivalent logicP logicQ)),
  ("nested.xor_self", .bin .xor logicP logicP),
  ("nested.nand_or", .bin .nand (.bin .or logicP logicQ) logicR),
  ("nested.or_and", .bin .or logicP (.bin .and logicQ logicR)),
  ("nested.and_or", .bin .and logicP (.bin .or logicQ logicR)),
  ("nonlinear.or_not_other", .bin .or logicP (.not logicQ)),
  ("quantifier.not_forall_body", .not (.all "y" (.bin .and (.var "y") logicQ))),
  ("quantifier.merge_forall", .bin .and (.all "y" (.bin .or (.var "y") logicP))
    (.all "y" (.bin .or (.var "y") logicQ))),
  ("quantifier.different_binders", .bin .and (.all "y" logicP) (.all "z" logicQ)),
  ("normal.atom", logicP)]

def logicSeeds : List (String × Logic.BExpr) :=
  Logic.catalog.map (fun e => (s!"pattern.{e.rule.id}", e.rule.lhs)) ++ logicExtraSeeds

def logicRuns : List (String × String × Logic.BExpr × Logic.BNormalization) :=
  Logic.profiles.flatMap fun p =>
    logicSeeds.map fun (name, e) => (p, name, e, Logic.normalize (Logic.profileRules p) fuel e)

def bruleJson (b : BuildInfo) (e : Logic.LogicEntry) (v : Verification) : Json :=
  let r := e.rule
  Json.mkObj ([
    ("id", jstr r.id),
    ("description", jstr r.description),
    ("variables", Json.arr (r.vars.map omv).toArray),
    ("pattern", r.lhs.toOMJson),
    ("replacement", r.rhs.toOMJson),
    ("conditions", Json.arr #[]),
    ("orientation", jstr "forward"),
    ("applicability", jstr "defined_pattern"),
    ("profiles", jstrs r.profiles),
    ("priority", toJson r.priority),
    ("symbols", jstrs (r.symbols.map OMSymbol.uri)),
    ("provenance", provenanceJson r.provenance),
    ("verification", Json.arr #[verificationJson b "OSR.Logic" v]),
    ("findings", jstrs e.findings)] ++
    (match r.legacyId with | some l => [("legacy_id", jstr l)] | none => []) ++
    (if r.independent.isEmpty then [] else
      [("independent", Json.arr (r.independent.map fun (v, x) =>
        Json.mkObj [("variable", jstr v), ("of", jstr x)]).toArray)]))

def logicRulesetJson (b : BuildInfo) (audited : List (Logic.LogicEntry × Verification)) : Json :=
  let syms := (((audited.map (·.1.rule.symbols)).flatten ++ [Domain.boolean.carrier]).eraseDups).filterMap Registry.lookup
  Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("ruleset", jstr "logic"),
    ("expression_encoding", Json.mkObj [
      ("standard", jstr "OpenMath 2.0 JSON encoding (2019 revision, section 3.3)"),
      ("cdbase", jstr OMSymbol.cdbase)]),
    ("build", Json.mkObj [
      ("generator", jstr "OpenSymbolicRules/Lean scripts/Export.lean"),
      ("lean_toolchain", jstr b.leanToolchain),
      ("mathlib_revision", jstr b.mathlibRevision),
      ("source_digest", jstr s!"sha256:{b.sourceDigest}")]),
    ("symbols", Json.arr (syms.map symbolJson).toArray),
    ("profiles", Json.mkObj (Logic.profiles.map fun p =>
      (p, Json.mkObj [("rules", jstrs ((Logic.profileRules p).map (·.id)))]))),
    ("rules", Json.arr (audited.map fun (e, v) => bruleJson b e v).toArray)]

def exportLogic (evalBRule : Name → MetaM Logic.BRule) (outDir : String) (build : BuildInfo) : MetaM Nat := do
  let ids := Logic.catalog.map (·.rule.id)
  unless ids.eraseDups.length == ids.length do
    throwError "duplicate rule identifiers in the Logic catalogue"
  let stuck := logicRuns.filter (!·.2.2.2.normal)
  unless stuck.isEmpty do
    throwError "logic: profiles do not terminate within {fuel} steps: {stuck.map fun r => (r.1, r.2.1)}"
  let termination ← Logic.profiles.mapM fun p => return (p, ← auditLogicTermination p)
  let mut audited := []
  for e in Logic.catalog do
    audited := audited ++ [(e, ← auditLogicEntry evalBRule e)]
  IO.FS.writeFile (outDir ++ "/logic.osr.json") ((logicRulesetJson build audited).pretty ++ "\n")
  let proved := (audited.filter (·.2.status == .proved)).length
  let certified := (audited.filter (·.2.certified)).length
  let report := Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("ruleset", jstr "logic"),
    ("build", Json.mkObj [("lean_toolchain", jstr build.leanToolchain),
      ("mathlib_revision", jstr build.mathlibRevision),
      ("source_digest", jstr s!"sha256:{build.sourceDigest}")]),
    ("metrics", Json.mkObj [
      ("rules_migrated", toJson audited.length),
      ("rules_exported", toJson audited.length),
      ("rules_not_migrated", toJson Logic.notMigrated.length),
      ("rules_with_findings", toJson (audited.filter (!·.1.findings.isEmpty)).length),
      ("boolean", Json.mkObj [("proved", toJson proved), ("certified", toJson certified),
        ("unproved", toJson 0), ("counterexample", toJson 0), ("unsupported", toJson 0),
        ("blocked_by_mapping_assurance", toJson (proved - certified))]),
      ("julia_execution", jstr "not measured by the exporter; see OpenSymbolicRules.jl test/test_osr_v1.jl")]),
    ("not_migrated", Json.arr (Logic.notMigrated.map fun (id, why) =>
      Json.mkObj [("legacy_id", jstr id), ("reason", jstr why)]).toArray),
    ("strategy", Json.mkObj [
      ("engine", jstr "OSR.Logic.normalize (reference rewriter, proved sound: OSR.Logic.normalize_sound)"),
      ("fuel", toJson fuel),
      ("seeds", toJson logicSeeds.length),
      ("profiles", Json.mkObj (Logic.profiles.map fun p =>
        let runs := logicRuns.filter (·.1 == p)
        (p, Json.mkObj [
          ("rules", jstrs ((Logic.profileRules p).map (·.id))),
          ("termination", (termination.lookup p).getD Json.null),
          ("terminates_on_seeds", toJson (runs.all (·.2.2.2.normal))),
          ("max_steps", toJson ((runs.map (·.2.2.2.trace.length)).foldl max 0))])))])]
  IO.FS.writeFile (outDir ++ "/logic.report.json") (report.pretty ++ "\n")
  let rows := audited.map fun (e, v) =>
    s!"| `{e.rule.id}` | `{e.rule.legacyId.getD "—"}` | {if v.certified then "proved, certified" else v.status.key} | `{e.proof}` |"
  let nm := String.intercalate "\n" (Logic.notMigrated.map fun (id, why) => s!"| `{id}` | {why} |")
  let profRows := Logic.profiles.map fun p =>
    let runs := logicRuns.filter (·.1 == p)
    let w := (logicTermination.find? (·.1 == p)).map (·.2.1.toString) |>.getD "—"
    let t := (logicTermination.find? (·.1 == p)).map (·.2.2.toString) |>.getD "—"
    s!"| `{p}` | {(Logic.profileRules p).length} | `{w}` | `{t}` | {(runs.map (·.2.2.2.trace.length)).foldl max 0} |"
  let md := s!"# Logic verification report

Generated by `scripts/Export.lean`. Do not edit by hand.

- Lean toolchain: `{build.leanToolchain}`
- Mathlib revision: `{build.mathlibRevision}`
- Source digest: `sha256:{build.sourceDigest}`
- Accepted axioms: `propext`, `Classical.choice`, `Quot.sound`

Rules are interpreted in the Boolean domain (carrier `setname2#Boolean`, Lean
`Bool`).  A rule is *certified* when its theorem `OSR.Logic.BRule.Holds rule`
(both sides have the same truth value for every assignment) is proved with
accepted axioms only **and** every OpenMath symbol it uses has a `reviewed` or
`formally_related` mapping.

## Metrics

| Metric | 𝔹 |
|---|---|
| Rules migrated | {audited.length} |
| Proved | {proved} |
| Certified | {certified} |
| Rules not migrated | {Logic.notMigrated.length} |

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
Each profile is also run on {logicSeeds.length} seeds with a budget of {fuel}
steps; these runs are the conformance cases.

| Profile | Rules | Weight | Theorem | Max steps |
|---|---|---|---|---|
" ++ String.intercalate "\n" profRows ++ "\n"
  IO.FS.writeFile (outDir ++ "/logic.report.md") md
  let cases := Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("suite", jstr "logic.rewrite"),
    ("ruleset", jstr "logic.osr.json"),
    ("source_digest", jstr s!"sha256:{build.sourceDigest}"),
    ("semantics", Json.mkObj [
      ("domain", jstr "boolean"),
      ("rules", jstr "the rules of the profile, unconditional only, in priority order"),
      ("strategy", jstr "outermost-leftmost: at each step, try the root (rules in order), then the arguments left to right; one rewrite per step"),
      ("matching", jstr "syntactic; a pattern variable occurring twice matches equal subterms; input OMV are constants"),
      ("fuel", toJson fuel),
      ("reference", jstr "OSR.Logic.normalize in OpenSymbolicRules/Lean (OSR/LogicCore.lean)")]),
    ("cases", Json.arr (logicRuns.map fun (p, name, e, n) =>
      Json.mkObj [
        ("id", jstr s!"{p}/{name}"),
        ("profile", jstr p),
        ("input", e.toOMJson),
        ("expected", n.result.toOMJson),
        ("trace", Json.arr (n.trace.map Json.str).toArray),
        ("normal", toJson n.normal)]).toArray)]
  IO.FS.writeFile (outDir ++ "/conformance/logic.cases.json") (cases.pretty ++ "\n")
  return audited.length

/-! ## Calculus -/

/-- Audit one calculus rule: declaration, well-formedness, registry symbols,
and for each listed domain a theorem of type exactly
`OSR.Calculus.CRule.Holds <decl> <domain>` with the standard axioms. -/
def auditCalcEntry (evalCRule : Name → MetaM Calculus.CRule) (e : Calculus.CEntry) : MetaM (List Verification) := do
  let r ← evalCRule e.ruleDecl
  unless r == e.rule do
    throwError "{e.rule.id}: catalogue rule differs from declaration {e.ruleDecl}"
  unless e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst ||
      e.rule.shape == .antiderivShared || e.rule.wellFormed do
    throwError "{e.rule.id}: ill-formed calculus rule"
  unless e.rule.recOk do
    throwError "{e.rule.id}: ill-formed residual integrals"
  unless e.rule.offCutReal.isEmpty && e.rule.offCutComplex.isEmpty do
    throwError "{e.rule.id}: a v1 statement does not read branch cuts"
  unless e.rule.excluded.isEmpty do
    throwError "{e.rule.id}: a v1 statement does not read excluded points"
  unless e.rule.conditionsOk do
    throwError "{e.rule.id}: conditions mention the bound variable or a non-antiderivative rule has conditions"
  for s in e.rule.symbols do
    if (Registry.lookup s).isNone then
      throwError "{e.rule.id}: OpenMath symbol {s.uri} is not in the registry"
  let mut out := []
  for d in [Domain.real, Domain.complex] do
    let assurance := Registry.mappingAssurance e.rule.symbols d
    match e.proofs.lookup d with
    | some thm =>
      let some info := (← getEnv).find? thm
        | throwError "{e.rule.id}: proof {thm} does not exist"
      unless info matches .thmInfo _ do
        throwError "{e.rule.id}: {thm} is not a theorem"
      let domainConst := match d with
        | .real => ``OSR.Domain.real
        | .complex => ``OSR.Domain.complex
        | .boolean => ``OSR.Domain.boolean
      let expected := mkApp2 (mkConst ``OSR.Calculus.CRule.Holds) (mkConst e.ruleDecl)
        (mkConst domainConst)
      unless info.type == expected do
        throwError "{e.rule.id}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
      let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
      let forbidden := axioms.filter (· ∉ standardAxioms)
      unless forbidden.isEmpty do
        throwError "{e.rule.id}: {thm} depends on forbidden axioms {forbidden}"
      let v : Verification :=
        { domain := d, status := .proved, theoremName := some thm,
          statement := some s!"OSR.Calculus.CRule.Holds {e.ruleDecl} {domainConst}", axioms,
          mappingAssurance := assurance, certified := assurance.certifiable }
      out := out ++ [v]
    | none =>
      match e.counterexamples.lookup d with
      | some thm =>
        let some info := (← getEnv).find? thm
          | throwError "{e.rule.id}: counterexample {thm} does not exist"
        let domainConst := match d with
          | .real => ``OSR.Domain.real
          | .complex => ``OSR.Domain.complex
          | .boolean => ``OSR.Domain.boolean
        let expected := mkApp (mkConst ``Not) (mkApp2 (mkConst ``OSR.Calculus.CRule.Holds)
          (mkConst e.ruleDecl) (mkConst domainConst))
        unless info.type == expected do
          throwError "{e.rule.id}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
        let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
        unless (axioms.filter (· ∉ standardAxioms)).isEmpty do
          throwError "{e.rule.id}: {thm} depends on forbidden axioms"
        let v : Verification :=
          { domain := d, status := .counterexample, theoremName := some thm,
            statement := some s!"¬ OSR.Calculus.CRule.Holds {e.ruleDecl} {domainConst}", axioms,
            mappingAssurance := assurance, certified := false }
        out := out ++ [v]
      | none =>
        let status := openStatus (e.unproved.contains d) assurance
        let v : Verification :=
          { domain := d, status, theoremName := none, statement := none, axioms := [],
            mappingAssurance := assurance, certified := false }
        out := out ++ [v]
  return out

/-- Inputs: every rule pattern, the patterns with another bound variable, and
inputs no rule matches. -/
def calcSeeds : List (String × Calculus.CTerm) :=
  (Calculus.catalog.map fun e =>
    let r := e.rule
    (s!"pattern.{r.id}", match r.shape with
      | .deriv => Calculus.CTerm.diff r.x r.body
      | .limit => Calculus.CTerm.limit r.point r.x r.body
      | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
        Calculus.CTerm.integral r.x r.body)) ++
  (Calculus.catalog.map fun e =>
    let r := e.rule
    let σ : Subst := [(r.x, .var "t")]
    (s!"renamed.{r.id}", match r.shape with
      | .deriv => Calculus.CTerm.diff "t" (r.body.subst σ)
      | .limit => Calculus.CTerm.limit r.point "t" (r.body.subst σ)
      | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
        Calculus.CTerm.integral "t" (r.body.subst σ))) ++
  [("independent.constant_body", .diff "t" (.app1 .sin (.var "u"))),
   ("independent.limit_of_constant", .limit (.int 1) "t" (.app1 .sin (.var "u"))),
   ("independent.body_mentions_bound", .diff "t" (.app2 .mul tvar (.var "u"))),
   ("nomatch.sin_of_double", .diff "t" (.app1 .sin (.app2 .mul (.int 2) tvar))),
   ("nomatch.limit_at_one", .limit (.int 1) "t" (.app2 .div (.app1 .sin tvar) tvar)),
   ("nomatch.square", .diff "t" (.pow tvar (.int 2))),
   ("normal.lambda", .lam "t" (.app1 .cos tvar))]

def calculusSet : CalcSet where
  name := "calculus"
  title := "Calculus"
  catalog := Calculus.catalog
  notMigrated := Calculus.notMigrated
  seeds := calcSeeds
  statement := "A derivative rule `diff(λx. F) ⟶ λx. G` states that wherever `F` is defined
near `t`, `v ↦ F[x := v]` has derivative `G[x := t]` at `t` (`HasDerivAt`). A
limit rule `limit(a, both_sides, λx. F) ⟶ L` states `Tendsto` along `𝓝[≠] a`."
  strategy := "Rules apply at the root of a `diff` or `limit` term (their bodies are field
expressions, to which no calculus rule applies); the result of a rule is a
lambda or a value, so normalization takes at most one step
(`OSR.Calculus.rewrite_result`)."

/-- Audit a calculus set and write its rule set, reports, and conformance cases
(for the Integration set: `exportIntegration`). -/
def exportCalcSet (evalCRule : Name → MetaM Calculus.CRule) (outDir : String) (build : BuildInfo) (cs : CalcSet) : MetaM Nat := do
  let ids := cs.catalog.map (·.rule.id)
  unless ids.eraseDups.length == ids.length do
    throwError "duplicate rule identifiers in the {cs.title} catalogue"
  let mut audited : Array (Calculus.CEntry × List Verification) := #[]
  for e in cs.catalog do
    audited := audited.push (e, ← withCurrHeartbeats (auditCalcEntry evalCRule e))
  let syms := ((audited.toList.map (exportedSymbols ·.1.rule false)).flatten.eraseDups).filterMap tableEntry?
  let doc := calcDocJson cs build (ids.map jstr).toArray (syms.map symbolJson).toArray
    (audited.map fun (e, vs) => calcRuleJson build e vs)
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.osr.json") (doc.pretty ++ "\n")
  let c := calcCountsOf (audited.toList.map (·.2))
  let withFindings := (audited.filter (!·.1.findings.isEmpty)).size
  let report := calcReportJson cs build audited.size withFindings c cs.seeds.length
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.report.json") (report.pretty ++ "\n")
  let rows := audited.toList.map fun (e, vs) => calcRow e vs
  let findings := (audited.toList.filter (!·.1.findings.isEmpty)).map (calcFinding ·.1)
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.report.md")
    (calcReportMd cs build audited.size c rows findings cs.seeds.length)
  let rules := cs.rules
  let cases := cs.seeds.toArray.map fun (name, t) => calcCaseJson name t (Calculus.rewrite rules t)
  IO.FS.writeFile (outDir ++ s!"/conformance/{cs.name}.cases.json")
    ((calcCasesJson cs build cases).pretty ++ "\n")
  return audited.size

def integrationSet : CalcSet where
  name := "integration"
  title := "Integration"
  -- discovered from `data/layout-v2.tsv` (`OSRExport/Integration.lean`)
  catalog := []
  -- read from `data/not-migrated.tsv` by `writeBase`
  notMigrated := []
  seeds := []
  statement := "An antiderivative rule `int(λx. F) ⟶ λx. G` (`calculus1#int`) states that
wherever `F` is defined near `t`, `G` is defined near `t` and `v ↦ G[x := v]`
has derivative `F[x := t]` at `t` (`HasDerivAt`), for every assignment of the
metavariables satisfying the rule's conditions. A recursive rule
`int(λx. F) ⟶ λx. G[int(λx. H)(x)]` states that the residual integrands are
defined near `t` and that, for every choice of antiderivatives of them, the
result is an antiderivative of `F`. A rule with excluded points (the condition
`osr1#away_from_zeros(λx. e)`) claims this only at the `t` near which `e` is defined
and not `0`, and that the points it leaves out are isolated. Each entry identifies its source rule and records its real and complex status separately.
A source rule may have additional, explicitly identified strengthened variants.
The table below counts catalogue entries. The v0.1 manifest defines RUBI load order.
The reference rewriter applies a
conditional rule only when its substituted conditions are closed and decided
true by exact rational arithmetic (`OSR.Cond.decide?`), and does not apply
recursive rules."
  strategy := "Rules apply at the root of an `int` term (their bodies are field expressions,
to which no calculus rule applies); the result of a rule is a lambda, so
normalization takes at most one step (`OSR.Calculus.rewrite_result`)."

/-! ### Symbol table entries of the heads

A reader rejects a rule set if a rule uses a symbol its table lacks, so the table lists the heads
(`OSR/Heads/`) next to the registry's symbols. -/

/-- The declared heads (constants of type `HeadSem` in `OSR.Heads`) with their symbols. -/
def headDecls : MetaM (List (OMSymbol × Name)) := do
  let env ← getEnv
  let decls := env.constants.fold (init := []) fun ds n info =>
    if info.type.isConstOf ``HeadSem && (`OSR.Heads).isPrefixOf n then n :: ds else ds
  decls.filterMapM fun n => do
    let s ← whnf (mkApp (mkConst ``HeadSem.sym) (mkConst n))
    unless s.isAppOfArity ``OMSymbol.mk 2 do return none
    let .lit (.strVal cd) ← whnf (s.getArg! 0) | return none
    let .lit (.strVal name) ← whnf (s.getArg! 1) | return none
    return some (⟨cd, name⟩, n)

/-- Check the settled heads (`OSRExport/SettledHeads.lean`): each is a declared head with a meaning in
its domains, has one entry for each domain, and its obligations are theorems.  Every other head has an open question. -/
def auditSettledHeads : MetaM Unit := do
  let heads ← headDecls
  for h in OSRExport.settledHeads do
    for d in h.domains do
      if (OSRExport.settledHeads.filter fun g => g.symbol == h.symbol && g.domains.contains d).length != 1 then
        throwError "settled heads: duplicate entry for {h.symbol.uri} ({d.key})"
    let some decl := heads.lookup h.symbol | throwError "settled heads: {h.symbol.uri} is not a head"
    for d in h.domains do
      let field := if d == .real then ``HeadSem.real else ``HeadSem.complex
      unless (← whnf (mkApp (mkConst field) (mkConst decl))).isAppOf ``Option.some do
        throwError "settled heads: {h.symbol.uri} has no meaning ({d.key})"
    h.obligations.forM auditObligation
  for (s, decl) in heads do
    for (d, field) in [(Domain.complex, ``HeadSem.complex), (.real, ``HeadSem.real)] do
      if (← whnf (mkApp (mkConst field) (mkConst decl))).isAppOf ``Option.some then
        if (OSRExport.settled? s d).isSome != (OSRExport.unresolved s d).isEmpty then
          throwError "settled heads: {s.uri} ({d.key}) needs an entry in `settledHeads` or an open \
            question, and not both"

/-- The table entry of a head: its declaration, its documentation as the definition, and in each
domain where it has a meaning the evidence for it (`OSRExport/SettledHeads.lean`), or the assurance
`provisional`. -/
def headEntry (s : OMSymbol) (decl : Name) (arity : Nat) : MetaM SymbolEntry := do
  let env ← getEnv
  let some mod := OSRExport.Discovery.moduleOf env decl | throwError "{decl} is not in a module"
  let doc := OSRExport.Discovery.strip ((← findDocString? env decl).getD "")
  let about := ((getModuleDoc? env mod).getD #[]).toList.map (OSRExport.Discovery.strip ·.doc)
  let text := "\n\n".intercalate ((doc :: about).filter (!·.isEmpty))
  if text.isEmpty then throwError "{decl}: a head needs a docstring; it is exported as its definition"
  let mut out := []
  for (dom, field) in [(Domain.complex, ``HeadSem.complex), (.real, ``HeadSem.real)] do
    let m ← whnf (mkApp (mkConst field) (mkConst decl))
    if m.isAppOf ``Option.some then
      let settled := OSRExport.settled? s dom
      out := { domain := dom, leanConst := decl,
               assurance := (settled.map (·.assurance)).getD .provisional,
               definedness := s!"the domain given in {decl} ({mod})",
               justification := match settled with
                 | some h => h.text ++ "\n\n" ++ text
                 | none => text,
               obligations := (settled.map (·.obligations)).getD [],
               unresolved := OSRExport.unresolved s dom } :: out
  return { symbol := s, arity,
           fragment := "a symbol with an OSR meaning of its own; the arity is the largest number \
             of arguments in this rule set", interpretations := out }

/-! ## The files of the Integration set without their rules -/

/-- The extension's semantics, as exported. -/
def fractionalSemantics : Json := Json.mkObj [
  ("id", jstr FractionalPower.extensionId),
  ("extends", jstr formatVersion),
  ("symbol", jstr powerSymbol.uri),
  ("real", jstr "u^p is Real.rpow u p, defined where u > 0, or u ≠ 0 and p is an integer; where p is a closed expression with an integer value k, also as in v1 (k ≥ 0 or u ≠ 0)"),
  ("complex", jstr "u^p is the principal Complex.cpow u p, defined where u is in Complex.slitPlane, or u ≠ 0 and p is an integer; where p is a closed expression with an integer value k, also as in v1 (k ≥ 0 or u ≠ 0)"),
  ("other_symbols", jstr "as in v1"),
  ("statement", jstr "OSR.Calculus.CRule.HoldsF: the v1 statement of the rule's shape with OSR.FractionalPower.evalF and DefinedF in place of OSR.eval and OSR.Defined"),
  ("v1_records", jstr "unchanged; a record here is separate evidence for the same rule under the extension"),
  ("reference", jstr "OSR.FractionalPower in OpenSymbolicRules/Lean (OSR/FractionalPower/Semantics.lean)")]

/-- The extension's file of `n` records, with the counts of `fracCountsOf` and `records` as its
records. -/
def fractionalDocJson (build : BuildInfo) (n : Nat) (c : Array Nat) (records : Array Json) :
    Json :=
  let dom (o : Nat) := Json.mkObj [
    ("proved", toJson (c.getD (o) 0)),
    ("counterexample", toJson (c.getD (o + 1) 0)),
    ("certified", toJson (c.getD (o + 2) 0))]
  Json.mkObj [
    ("osr_format", jstr formatVersion),
    ("extension", fractionalSemantics),
    ("ruleset", jstr "integration"),
    ("rules_file", jstr "integration.osr.json"),
    ("build", Json.mkObj [
      ("generator", jstr "OpenSymbolicRules/Lean scripts/Export.lean"),
      ("lean_toolchain", jstr build.leanToolchain),
      ("mathlib_revision", jstr build.mathlibRevision),
      ("source_digest", jstr s!"sha256:{build.sourceDigest}")]),
    ("metrics", Json.mkObj [("records", toJson n),
      ("real", dom 0), ("complex", dom 3)]),
    ("records", Json.arr records)]

/-- The extension's Markdown report (`rows` from `fractionalRow`). -/
def fractionalMd (build : BuildInfo) (n : Nat) (c : Array Nat) (rows : List String) : String :=
  s!"# Integration under `{FractionalPower.extensionId}`

Generated by `scripts/Export.lean`. Do not edit by hand.

- Lean toolchain: `{build.leanToolchain}`
- Mathlib revision: `{build.mathlibRevision}`
- Source digest: `sha256:{build.sourceDigest}`
- Accepted axioms: `propext`, `Classical.choice`, `Quot.sound`

The extension reads `arith1#power` at non-integer exponents: over ℝ as
`Real.rpow u p` where `u > 0`, over ℂ as the principal `Complex.cpow u p`
where `u` is off the cut; an integer exponent is the integer power of a
nonzero base, and a closed integer exponent keeps its v1 meaning. The v1
records in `integration.osr.json` are unchanged.

| Metric | ℝ | ℂ |
|---|---|---|
| Records | {n} | {n} |
| Proved | {c.getD 0 0} | {c.getD 3 0} |
| Counterexamples | {c.getD 1 0} | {c.getD 4 0} |
| Certified | {c.getD 2 0} | {c.getD 5 0} |

| Rule | ℝ | ℂ |
|---|---|---|
" ++ String.intercalate "\n" rows ++ "\n"

/-- `data/not-migrated.tsv`: the rules with no statement (legacy id, reason).  `#` lines are
comments and the first other line is the header. -/
def readNotMigrated (path : System.FilePath) : IO (List (String × String)) := do
  let rows := OSRText.tableRows (← IO.FS.readFile path)
  (rows.toList.drop 1).mapM fun
    | #[id, why] => pure (id, why)
    | row => throw <| IO.userError s!"{path}: expected two columns: {row}"

/-! ## The base part -/

/-- The arity written for a head; the largest number of arguments in the exported rules replaces it. -/
def arityMark : Nat := 99999

/-- The symbol table's entries, as fields: the symbol, how its entry is to be used, and its text (as an element
of the table, and as the last one).  The use is `table`, `head` (`arityMark` stands for the arity), or `error`, with
the reason instead of the text: an error only if a rule uses the symbol. -/
def symbolRecords : MetaM (List String) := do
  let heads ← headDecls
  let own := [awayFromZerosSymbol, offCutRealSymbol, offCutRealThinSymbol, offCutComplexSymbol,
    integerIntervalSymbol]
  let syms := (own ++ Registry.entries.map (·.symbol) ++ heads.map (·.1)).eraseDups
  syms.mapM fun s => do
    let record (use : String) (e : SymbolEntry) :=
      let j := symbolJson e
      joinFields [s.uri, use, OSRText.renderAt "" 2 1 j, OSRText.renderAt "" 2 2 j]
    if let some e := tableEntry? s then return ← record "table" e
    let failed (m : String) := joinFields [s.uri, "error", m, m]
    match heads.filter (·.1 == s) with
    | [(_, decl)] =>
      try record "head" (← headEntry s decl arityMark)
      catch e => failed (← e.toMessageData.toString)
    | ds => failed s!"{s.uri} is the symbol of several heads: {ds.map (·.2)}"

/-- Stands for elements that `scripts/export_parts.py` puts in: an array of two strings too long for a line. -/
def elementsMark (what : String) : Array Json :=
  #[jstr (s!"@@{what}@@".pushn 'A' 96), jstr (s!"@@{what}@@".pushn 'B' 96)]

/-- Audit the registry, the settled heads, and the rule sets with a catalogue, and write their files, the symbol
table's entries, and the files of the Integration set without their elements to `outDir`.  In the latter,
numbers from 99901 stand for the counts. -/
def writeBase (evalRule : Name → MetaM Rule) (evalBRule : Name → MetaM Logic.BRule)
    (evalCRule : Name → MetaM Calculus.CRule) (outDir : String) (build : BuildInfo) : MetaM Unit := do
  auditRegistry
  auditSettledHeads
  IO.FS.createDirAll (outDir ++ "/files/conformance")
  let files := outDir ++ "/files"
  let registry := Json.mkObj [
    ("osr_format", Json.str formatVersion),
    ("cdbase", Json.str OMSymbol.cdbase),
    ("symbols", Json.arr (Registry.entries.map symbolJson).toArray)]
  IO.FS.writeFile (files ++ "/registry.json") (registry.pretty ++ "\n")
  for rs in ruleSets do
    let n ← exportRuleSet evalRule files build rs
    logInfo m!"audited {n} {rs.name} rules"
  logInfo m!"audited {← exportLogic evalBRule files build} logic rules"
  logInfo m!"audited {← exportCalcSet evalCRule files build calculusSet} calculus rules"
  IO.FS.writeFile (outDir ++ "/symbols") (recordSep.intercalate (← symbolRecords))
  -- The files of the Integration set.
  let cs := { integrationSet with notMigrated := ← readNotMigrated "data/not-migrated.tsv" }
  let shell (name text : String) := IO.FS.writeFile (outDir ++ "/shell." ++ name) (text ++ "\n")
  let shellMd (name text : String) := IO.FS.writeFile (outDir ++ "/shell." ++ name) text
  let n := 99901
  let counts (from_ k : Nat) := (Array.range k).map (from_ + ·)
  shell "osr.json" (calcDocJson cs build (elementsMark "ids") (elementsMark "symbols")
    (elementsMark "rules")).pretty
  shell "report.json" (calcReportJson cs build n 99902 (counts 99904 12) 99903).pretty
  shellMd "report.md" (calcReportMd cs build n (counts 99904 12) ["@@rows@@"] ["@@findings@@"] 99903)
  shell "cases.json" (calcCasesJson cs build (elementsMark "cases")).pretty
  shell "fractional.json" (fractionalDocJson build n (counts 99904 6) (elementsMark "records")).pretty
  shellMd "fractional.report.md" (fractionalMd build n (counts 99904 6) ["@@rows@@"])

end OSRExport
