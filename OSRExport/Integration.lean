import OSR.FractionalPower.Entry
import OSR.HeadSemantics
import OSRExport.CalculusText
import OSRExport.Discovery
import OSRExport.RuleIndex

/-!
# The parts of an Integration section

The Integration set is exported section by section, a section being the rows of `data/layout-v2.tsv` with one
stated module.  A section has three parts (`scripts/export_parts.py` says when each is reused and puts them
together):

* **rules**: formulas, conditions, identifiers, names;
* **status**: which proofs exist, over what, with which axioms, and the findings;
* **cases**: the conformance cases.
-/

open Lean Meta OSR OSR.Export

namespace OSRExport

/-- The seed of an Integration rule's pattern. -/
def patternSeed (e : Calculus.CEntry) : String × Calculus.CTerm :=
  (s!"pattern.{e.rule.id}", .integral e.rule.x e.rule.body)

/-- The seed of an Integration rule's pattern with the bound variable renamed to `t`. -/
def renamedSeed (e : Calculus.CEntry) : String × Calculus.CTerm :=
  (s!"renamed.{e.rule.id}", .integral "t" (e.rule.body.subst [(e.rule.x, .var "t")]))

/-- The seeds of the Integration set beyond the rule patterns. -/
def intExtraSeeds : List (String × Calculus.CTerm) :=
  [("independent.body_mentions_bound", .integral "t" tvar),
   ("independent.constant_of_other_variable", .integral "t" (.app1 .sin (.var "u"))),
   ("nomatch.derivative", .diff "t" (.var "u")),
   ("normal.lambda", .lam "t" (.app2 .mul (.var "u") tvar)),
   ("decided.power_cubic", .integral "t" (.pow tvar (.int 3))),
   ("decided.power_minus_two", .integral "t" (.pow tvar (.int (-2)))),
   ("decided.power_minus_one", .integral "t" (.pow tvar (.int (-1)))),
   ("decided.sin_log_literal", .integral "t" (.app1 .sin (.app2 .mul (.int 1)
     (.app2 .add (.int 0) (.app2 .mul (.int 1) (.app1 .ln (.app2 .mul (.int 1)
       (.pow tvar (.int 1))))))))),
   ("undecided.power_symbolic", .integral "t" (.pow tvar (.var "m")))]

/-! ### From discovered proofs to entries and verification records

The Integration rules and their `fractional_powers/1` records come from `data/layout-v2.tsv`
and the theorems found by name (`OSRExport.Discovery`). -/

/-- The tag of a counterexample's finding: none for the v1 statement. -/
def findingTag : Discovery.Kind → String
  | .holds => ""
  | .holdsF => "fractional_powers/1: "
  | .holdsX => "core v2: "
  | .holdsFX => "core v2, fractional_powers/1: "

/-- The v1 entry of a discovered rule: its `Holds` proofs and counterexamples, and as findings
its notes (`data/rule-notes.tsv`) and the docstrings of all its counterexamples (tagged with their statement when not v1). -/
def entryOf (d : Discovery.Discovered) : Calculus.CEntry :=
  let pick (refuted : Bool) := d.found.toList.filterMap fun f =>
    if f.claim.kind == .holds && f.claim.refuted == refuted then some (f.claim.domain, f.thm)
    else none
  { rule := d.rule, ruleDecl := d.row.ruleDecl, proofs := pick false,
    counterexamples := pick true,
    findings := (excludedFinding d.rule ++ offCutFinding d.rule d.offCutThin ++ d.row.notes ++
      d.found.toList.filterMap fun f => f.finding.map (findingTag f.claim.kind ++ ·)).eraseDups }

/-- The symbols of a rule that must be in the registry: all but its head symbols (core v2 heads
have their meaning in `OSR/Heads/`, not in the registry). -/
def registrySymbols (r : Calculus.CRule) : List OMSymbol :=
  let heads := r.headSymbols
  r.symbols.filter (!heads.contains ·)

/-- The checks of a rule's value (as `auditCalcEntry` does for the calculus set). -/
def checkIntRule (r : Calculus.CRule) : MetaM Unit := do
  unless r.shape == .antiderivRec || r.shape == .antiderivSubst ||
      r.shape == .antiderivShared || r.wellFormed do
    throwError "{r.id}: ill-formed calculus rule"
  unless r.recOk do
    throwError "{r.id}: ill-formed residual integrals"
  unless r.excludedOk do
    throwError "{r.id}: ill-formed excluded points"
  unless r.offCutOk do
    throwError "{r.id}: ill-formed branch cuts"
  unless r.conditionsOk do
    throwError "{r.id}: conditions mention the bound variable or a non-antiderivative rule has conditions"
  for s in registrySymbols r do
    if (Registry.lookup s).isNone then
      throwError "{r.id}: OpenMath symbol {s.uri} is not in the registry"

/-- The record of one found theorem. -/
def foundVerification (d : Discovery.Discovered) (f : Discovery.Found) (assurance : Assurance) :
    Verification :=
  { domain := f.claim.domain, status := if f.claim.refuted then .counterexample else .proved,
    theoremName := some f.thm, statement := some (Discovery.statementText d.row.ruleDecl f.claim),
    axioms := f.axioms, mappingAssurance := assurance,
    certified := !f.claim.refuted && assurance.certifiable }

/-- The Integration records of a discovered rule, per domain: the `Holds` and `HoldsX` proofs,
else their counterexamples, else an open status (`unsupported` where the rule has no
instance, or no point with a value of both sides). -/
def intVerifications (d : Discovery.Discovered) : List Verification :=
  [Domain.real, .complex].flatMap fun dom =>
    let assurance := d.assurance d.rule.symbols dom
    let mine := d.found.toList.filter fun f =>
      f.claim.domain == dom && (f.claim.kind == .holds || f.claim.kind == .holdsX)
    let proofs := mine.filter (!·.claim.refuted)
    let chosen := if proofs.isEmpty then mine else proofs
    if chosen.isEmpty then
      [{ domain := dom, theoremName := none,
         status := if (d.row.noInstance ++ d.row.noCommonDomain).contains dom then .unsupported
            else openStatus false assurance,
         statement := none, axioms := [], mappingAssurance := assurance, certified := false }]
    else chosen.map fun f => foundVerification d f assurance

/-- The `fractional_powers/1` record of a discovered rule (its `HoldsF` and `HoldsFX` proofs and
counterexamples), if it has any.  The mapping assurance is that of the rule's symbols other than
`arith1#power`, whose extension reading is related to CMP 1 by `real_pow_cmp1` and
`complex_pow_cmp1`. -/
def fracOf (d : Discovery.Discovered) : Option (FractionalPower.Entry × List Verification) :=
  let mine := d.found.toList.filter (·.claim.kind.fractional)
  if mine.isEmpty then none else
  let pick (refuted : Bool) := mine.filterMap fun f =>
    if f.claim.kind == .holdsF && f.claim.refuted == refuted then some (f.claim.domain, f.thm)
    else none
  let vs := [Domain.real, .complex].flatMap fun dom =>
    (mine.filter (·.claim.domain == dom)).map fun f =>
      foundVerification d f
        (d.assurance (d.rule.symbols.filter (· != powerSymbol)) dom)
  some ({ rule := d.rule, ruleDecl := d.row.ruleDecl, proofs := pick false,
          counterexamples := pick true }, vs)

/-- A verification of a core v2 statement (`HoldsX`, `HoldsFX`). -/
def isCoreV2 (v : Verification) : Bool :=
  match v.statement with
  | some s => (s.splitOn "CRule.HoldsX ").length > 1 || (s.splitOn "CRule.HoldsFX ").length > 1
  | none => false

/-- A verification record of a discovered theorem: its module is the theorem's, and a core v2
statement is marked `"semantics": "core_v2"`. -/
def discoveredVerificationJson (build : BuildInfo) (env : Environment) (v : Verification) : Json :=
  let module := match v.theoremName.bind (Discovery.moduleOf env) with
    | some m => toString m
    | none => "OSR.Calculus"
  let j := verificationJson build module v
  if isCoreV2 v then j.mergeObj (Json.mkObj [("semantics", jstr "core_v2")]) else j

/-- The counts of the extension's report, ℝ then ℂ: proved, counterexample, certified. -/
def fracCountsOf (vss : List (List Verification)) : Array Nat := Id.run do
  let kinds : List (Verification → Bool) :=
    [(·.status == .proved), (·.status == .counterexample), (·.certified)]
  let mut out := #[]
  for d in [Domain.real, Domain.complex] do
    for p in kinds do
      out := out.push (vss.filter fun vs => vs.any fun v => v.domain == d && p v).length
  return out

/-- A record as JSON; a verification's module is that of its theorem. -/
def fractionalRecordJson (build : BuildInfo) (env : Environment) (e : FractionalPower.Entry)
    (vs : List Verification) : Json :=
  let moduleOf (v : Verification) : String :=
    match v.theoremName.bind env.getModuleIdxFor? with
    | some i => toString (env.header.moduleNames[i.toNat]?.getD .anonymous)
    | none => "OSR.FractionalPower"
  Json.mkObj ([
    ("id", jstr e.rule.id),
    ("verification", Json.arr (vs.map fun v =>
      (let j := verificationJson build (moduleOf v) v
       if isCoreV2 v then j.mergeObj (Json.mkObj [("semantics", jstr "core_v2")]) else j).mergeObj
        (Json.mkObj [("extension", jstr FractionalPower.extensionId)])).toArray)] ++
    (match e.rule.legacyId with | some l => [("legacy_id", jstr l)] | none => []))

/-- A record's row in the extension's report. -/
def fractionalRow (e : FractionalPower.Entry) (vs : List Verification) : String :=
  let cell (d : Domain) : String :=
    match vs.find? (·.domain == d) with
    | some v => s!"`{(v.theoremName.map toString).getD "—"}`" ++
        (if v.status == .counterexample then " (counterexample)"
         else if v.certified then " (certified)"
         else s!" (not certified: {v.mappingAssurance.key} mapping)")
    | none => "—"
  s!"| `{e.rule.id}` | {cell .real} | {cell .complex} |"

/-- The rows of the layout ordered by stated module, in the order of first appearance. -/
def layoutSections (rows : Array OSRExport.Discovery.Row) : Array OSRExport.Discovery.Row := Id.run do
  let mut order : Array Name := #[]
  let mut groups : Std.HashMap Name (Array OSRExport.Discovery.Row) := {}
  for r in rows do
    unless groups.contains r.statedModule do order := order.push r.statedModule
    groups := groups.insert r.statedModule ((groups.getD r.statedModule #[]).push r)
  return order.flatMap fun m => groups.getD m #[]

/-! ## The rules part -/

/-- `s` with its length, so that a sequence of them can be read in one way only. -/
def quoted (s : String) : String := s!"{s.length}:{s}"

/-- An expression as text; different expressions have different texts (the exported JSON is the same for
`a + b` and for a head `arith1#plus`). -/
def exprCode (acc : String) : OSR.Expr → String
  | .var n => acc ++ "v" ++ quoted n
  | .int z => acc ++ "i" ++ quoted (toString z)
  | .const c => acc ++ "c" ++ quoted (reprStr c)
  | .app1 o a => exprCode (acc ++ "1" ++ quoted (reprStr o)) a
  | .app2 o a b => exprCode (exprCode (acc ++ "2" ++ quoted (reprStr o)) a) b
  | .pow a b => exprCode (exprCode (acc ++ "p") a) b
  | .nil => acc ++ "n"
  | .cons a as => exprCode (exprCode (acc ++ "l") a) as
  | .head s as => exprCode (acc ++ "h" ++ quoted s.uri) as
  | .fn f as => exprCode (acc ++ "f" ++ quoted f) as
  | .bind s x bs as => exprCode (exprCode (acc ++ "b" ++ quoted s.uri ++ quoted x) bs) as

/-- What a rule's conformance cases depend on besides the rules they are rewritten with. -/
def seedCode (r : Calculus.CRule) : String := exprCode (quoted r.x) r.body

/-- What `CRule.apply?` reads of a rule.  Only a rule with a v1 proof is applied: nothing for the others. -/
def engineCode (r : Calculus.CRule) : String :=
  if r.isV1 then
    exprCode (seedCode r ++ quoted (reprStr r.shape) ++ quoted (reprStr r.independent) ++
      quoted (reprStr r.conditions)) r.result
  else ""

/-- The exported form of a rule gives the rule back.  Returns the largest number of arguments of each symbol. -/
def ruleArities (r : Calculus.CRule) : MetaM (Std.HashMap (String × String) Nat) := do
  if r.headSymbols.isEmpty then return {}
  let j := Json.arr (#[r.patternOM.toJson, r.replacementOM.toJson] ++
    ((r.conditions.map condJson) ++ r.excluded.map (awayJson r.x) ++ offCutJson r false).toArray)
  let std := standardForm j
  unless ruleForm std == j do
    throwError "{r.id}: the exported form of a sum or a derivative does not give the rule back"
  return OSRText.addArities {} std

/-- The members of a rule's object before and after `findings`, without `verification` and `findings`, which
are in the status part.  `thin` and `last`: `exportedSymbols`, `renderElement`. -/
def ruleMembers (build : BuildInfo) (r : Calculus.CRule) (thin last : Bool) : MetaM (List String) := do
  let e : Calculus.CEntry := { rule := r, ruleDecl := .anonymous, proofs := [], findings := [] }
  let some ms := OSRText.members? 2 (if last then 2 else 1) (OSRText.constantHeads (calcRuleJson build e [] (thin := thin)))
    | throwError "{r.id}: the object of the rule fits on one line"
  let text (p : String → Bool) := ",\n   ".intercalate ((ms.filter (p ·.1)).toList.map (·.2))
  return [text fun k => "findings" < k && k != "verification", text (· < "findings")]

/-- A rule in the rules part.  The fields: identifier, `seedCode`, `engineCode`, symbols, symbols if thin, arities
(`uri n`), and `ruleMembers`; the latter also if thin (empty if the rule has no branch cuts over ℝ), and both as the
last rule of the file (empty unless it is the last of its section). -/
def ruleRecord (build : BuildInfo) (r : Calculus.CRule) (last : Bool) : MetaM String := do
  let cut := !r.offCutReal.isEmpty
  let syms (thin : Bool) := " ".intercalate ((exportedSymbols r thin).map (·.uri))
  let arities := (← ruleArities r).toList.map fun ((cd, name), n) => s!"{OMSymbol.uri ⟨cd, name⟩} {n}"
  let part (thin last want : Bool) := if want then ruleMembers build r thin last else pure ["", ""]
  joinFields ([r.id, seedCode r, engineCode r, syms false, syms true, "\n".intercalate (arities.mergeSort (· ≤ ·))] ++
    (← part false false true) ++ (← part true false cut) ++ (← part false true last) ++
    (← part true true (cut && last)))

/-! ## The status part -/

/-- A rule in the status part.  The fields: identifier, whether what it leaves out over ℝ is thin, whether the
reference engine applies it (a v1 proof over ℝ), the members `verification` and `findings`, `calcCountsOf`, its
row in the report, its findings there (empty if there are none), and its fractional-power record: as an element, as the
last one, `fracCountsOf`, and its row (all empty if there is none). -/
def statusRecord (build : BuildInfo) (env : Environment) (d : Discovery.Discovered) : MetaM String := do
  checkIntRule d.rule
  let e := entryOf d
  let vs := intVerifications d
  let member (k : String) (j : Json) := OSRText.renderMember "" 3 1 k (OSRText.constantHeads j)
  let counts (a : Array Nat) := " ".intercalate (a.toList.map toString)
  let flag (b : Bool) := if b then "1" else "0"
  let frac := match fracOf d with
    | none => ["", "", "", ""]
    | some (f, vs) =>
      let j := fractionalRecordJson build env f vs
      [renderElement j, renderElement j (last := true), counts (fracCountsOf [vs]), fractionalRow f vs]
  joinFields ([d.rule.id, flag d.offCutThin, flag (e.proofs.lookup .real).isSome,
    member "verification" (.arr (vs.map (discoveredVerificationJson build env)).toArray),
    member "findings" (jstrs e.findings), counts (calcCountsOf [vs]), calcRow e vs,
    if e.findings.isEmpty then "" else calcFinding e] ++ frac)

/-! ## The cases part -/

/-- The two conformance cases of a rule, each with the first rule of `index` that applies. -/
def caseRecord (index : RuleIndex) (r : Calculus.CRule) : MetaM String :=
  let e : Calculus.CEntry := { rule := r, ruleDecl := .anonymous, proofs := [], findings := [] }
  let case (s : String × Calculus.CTerm) := renderElement (calcCaseJson s.1 s.2 (index.rewrite s.2))
  joinFields [r.id, case (patternSeed e), case (renamedSeed e)]

/-- The cases of no rule: each as an element, and as the last one. -/
def extraCaseRecords (index : RuleIndex) : MetaM (List String) :=
  intExtraSeeds.mapM fun (name, t) =>
    let j := calcCaseJson name t (index.rewrite t)
    joinFields [renderElement j, renderElement j (last := true)]

/-! ## What a module declares -/

/-- A module's imports, and its declarations that discovery looks up by name: rules, heads, lists of heads, and
theorems with the ending of a proof's name. -/
def moduleRecord (env : Environment) (mod : Name) : MetaM String := do
  let some i := env.getModuleIdx? mod | throwError "{mod} is not imported"
  let some data := env.header.moduleData[i.toNat]? | throwError "{mod} has no data"
  let mut names := #[]
  for n in data.constNames, info in data.constants do
    let .str _ last := n | continue
    if info.type.isConstOf ``HeadSem then names := names.push s!"head {n}"
    else if info.type.isConstOf ``Calculus.CRule then names := names.push s!"rule {n}"
    else if last == "heads" || last.endsWith "_real" || last.endsWith "_complex" ||
        last.endsWith "_no_common_real_domain" then
      names := names.push s!"name {n}"
  joinFields [toString mod, " ".intercalate (data.imports.toList.map (toString ·.module)),
    "\n".intercalate names.toList]

end OSRExport
