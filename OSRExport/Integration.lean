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
def patternSeed (e : Calculus.CalculusCatalogEntry) : String × Calculus.CalculusTerm :=
  (s!"pattern.{e.rule.id}", .integral e.rule.x e.rule.body)

/-- The seed of an Integration rule's pattern with the bound variable renamed to `t`. -/
def renamedSeed (e : Calculus.CalculusCatalogEntry) : String × Calculus.CalculusTerm :=
  (s!"renamed.{e.rule.id}", .integral "t" (e.rule.body.subst [(e.rule.x, .var "t")]))

/-- The seeds of the Integration set beyond the rule patterns. -/
def integrationExtraSeeds : List (String × Calculus.CalculusTerm) :=
  [("independent.body_mentions_bound", .integral "t" boundVariableT),
   ("independent.constant_of_other_variable", .integral "t" (.app1 .sin (.var "u"))),
   ("nomatch.derivative", .diff "t" (.var "u")),
   ("normal.lambda", .lam "t" (.app2 .mul (.var "u") boundVariableT)),
   ("decided.power_cubic", .integral "t" (.pow boundVariableT (.int 3))),
   ("decided.power_minus_two", .integral "t" (.pow boundVariableT (.int (-2)))),
   ("decided.power_minus_one", .integral "t" (.pow boundVariableT (.int (-1)))),
   ("decided.sin_log_literal", .integral "t" (.app1 .sin (.app2 .mul (.int 1)
     (.app2 .add (.int 0) (.app2 .mul (.int 1) (.app1 .ln (.app2 .mul (.int 1)
       (.pow boundVariableT (.int 1))))))))),
   ("undecided.power_symbolic", .integral "t" (.pow boundVariableT (.var "m")))]

/-! ### From discovered proofs to entries and verification records

The Integration rules and their `fractional_powers/1` records come from `data/layout-v2.tsv`
and the theorems found by name (`OSRExport.Discovery`). -/

/-- The tag of a counterexample's finding: none for the v1 statement. -/
def findingTag : Discovery.StatementKind → String
  | .holds => ""
  | .holdsF => "fractional_powers/1: "
  | .holdsX => "core v2: "
  | .holdsFX => "core v2, fractional_powers/1: "

/-- The v1 entry of a discovered rule: its `Holds` proofs and counterexamples, and as findings
its notes (`data/rule-notes.tsv`) and the docstrings of all its counterexamples (tagged with their statement when not v1). -/
def calculusEntryOfDiscovered (d : Discovery.DiscoveredRule) : Calculus.CalculusCatalogEntry :=
  let pick (refuted : Bool) := d.found.toList.filterMap fun f =>
    if f.claim.kind == .holds && f.claim.refuted == refuted then some (f.claim.domain, f.thm)
    else none
  { rule := d.rule, ruleDecl := d.row.ruleDecl, proofs := pick false,
    counterexamples := pick true,
    findings := (excludedPointsFinding d.rule ++ branchCutFinding d.rule d.offCutThin ++ d.row.notes ++
      d.found.toList.filterMap fun f => f.finding.map (findingTag f.claim.kind ++ ·)).eraseDups }

/-- The symbols of a rule that must be in the registry: all but its head symbols (core v2 heads
have their meaning in `OSR/Heads/`, not in the registry). -/
def registrySymbols (r : Calculus.CalculusRule) : List OpenMathSymbol :=
  let heads := r.headSymbols
  r.symbols.filter (!heads.contains ·)

/-- The checks of a rule's value (as `auditCalculusEntry` does for the calculus set). -/
def checkIntegrationRule (r : Calculus.CalculusRule) : MetaM Unit := do
  unless r.shape == .antiderivRec || r.shape == .antiderivSubst ||
      r.shape == .antiderivShared || r.wellFormed do
    throwError "{r.id}: ill-formed calculus rule"
  unless r.residualIntegralsWellFormed do
    throwError "{r.id}: ill-formed residual integrals"
  unless r.excludedPointsWellFormed do
    throwError "{r.id}: ill-formed excluded points"
  unless r.branchCutsWellFormed do
    throwError "{r.id}: ill-formed branch cuts"
  unless r.conditionsWellFormed do
    throwError "{r.id}: conditions mention the bound variable or a non-antiderivative rule has conditions"
  for s in registrySymbols r do
    if (Registry.lookup s).isNone then
      throwError "{r.id}: OpenMath symbol {s.uri} is not in the registry"

/-- The record of one found theorem. -/
def foundVerification (d : Discovery.DiscoveredRule) (f : Discovery.FoundTheorem) (assurance : Assurance) :
    Verification :=
  { domain := f.claim.domain, status := if f.claim.refuted then .counterexample else .proved,
    theoremName := some f.thm, statement := some (Discovery.statementText d.row.ruleDecl f.claim),
    axioms := f.axioms, mappingAssurance := assurance,
    certified := !f.claim.refuted && assurance.certifiable }

/-- The Integration records of a discovered rule, per domain: the `Holds` and `HoldsForIntegerExponentsWithHeads` proofs,
else their counterexamples, else an open status (`unsupported` where the rule has no
instance, or no point with a value of both sides). -/
def integrationVerifications (d : Discovery.DiscoveredRule) : List Verification :=
  [Domain.real, .complex].flatMap fun dom =>
    let assurance := d.assurance d.rule.symbols dom
    let mine := d.found.toList.filter fun f =>
      f.claim.domain == dom && (f.claim.kind == .holds || f.claim.kind == .holdsX)
    let proofs := mine.filter (!·.claim.refuted)
    let chosen := if proofs.isEmpty then mine else proofs
    if chosen.isEmpty then
      [{ domain := dom, theoremName := none,
         status := if (d.row.noInstance ++ d.row.noCommonDomain).contains dom then .unsupported
            else statusWithoutProof false assurance,
         statement := none, axioms := [], mappingAssurance := assurance, certified := false }]
    else chosen.map fun f => foundVerification d f assurance

/-- The `fractional_powers/1` record of a discovered rule (its `HoldsForAllExponents` and `HoldsForAllExponentsWithHeads` proofs and
counterexamples), if it has any.  The mapping assurance is that of the rule's symbols other than
`arith1#power`, whose extension reading is related to CMP 1 by `real_extension_pow_eq_exp_mul_log` and
`complex_extension_pow_eq_exp_mul_log`. -/
def fractionalPowerEntry? (d : Discovery.DiscoveredRule) : Option (FractionalPower.ExportEntry × List Verification) :=
  let mine := d.found.toList.filter (·.claim.kind.isFractional)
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

/-- A verification of a core v2 statement (`HoldsForIntegerExponentsWithHeads`, `HoldsForAllExponentsWithHeads`). -/
def isCoreV2 (v : Verification) : Bool :=
  match v.statement with
  | some s => (s.splitOn "CalculusRule.HoldsForIntegerExponentsWithHeads ").length > 1 || (s.splitOn "CalculusRule.HoldsForAllExponentsWithHeads ").length > 1
  | none => false

/-- A verification record of a discovered theorem: its module is the theorem's, and a core v2
statement is marked `"semantics": "core_v2"`. -/
def discoveredVerificationJson (build : BuildInfo) (env : Environment) (v : Verification) : Json :=
  let module := match v.theoremName.bind (Discovery.declaringModule? env) with
    | some m => toString m
    | none => "OSR.Calculus"
  let j := verificationJson build module v
  if isCoreV2 v then j.mergeObj (Json.mkObj [("semantics", jsonString "core_v2")]) else j

/-- The counts of the extension's report, ℝ then ℂ: proved, counterexample, certified. -/
def fractionalPowerStatusCounts (vss : List (List Verification)) : Array Nat := Id.run do
  let kinds : List (Verification → Bool) :=
    [(·.status == .proved), (·.status == .counterexample), (·.certified)]
  let mut out := #[]
  for d in [Domain.real, Domain.complex] do
    for p in kinds do
      out := out.push (vss.filter fun vs => vs.any fun v => v.domain == d && p v).length
  return out

/-- A record as JSON; a verification's module is that of its theorem. -/
def fractionalRecordJson (build : BuildInfo) (env : Environment) (e : FractionalPower.ExportEntry)
    (vs : List Verification) : Json :=
  let moduleOf (v : Verification) : String :=
    match v.theoremName.bind env.getModuleIdxFor? with
    | some i => toString (env.header.moduleNames[i.toNat]?.getD .anonymous)
    | none => "OSR.FractionalPower"
  Json.mkObj ([
    ("id", jsonString e.rule.id),
    ("verification", Json.arr (vs.map fun v =>
      (let j := verificationJson build (moduleOf v) v
       if isCoreV2 v then j.mergeObj (Json.mkObj [("semantics", jsonString "core_v2")]) else j).mergeObj
        (Json.mkObj [("extension", jsonString FractionalPower.extensionId)])).toArray)] ++
    (match e.rule.legacyId with | some l => [("legacy_id", jsonString l)] | none => []))

/-- A record's row in the extension's report. -/
def fractionalPowerReportRow (e : FractionalPower.ExportEntry) (vs : List Verification) : String :=
  let cell (d : Domain) : String :=
    match vs.find? (·.domain == d) with
    | some v => s!"`{(v.theoremName.map toString).getD "—"}`" ++
        (if v.status == .counterexample then " (counterexample)"
         else if v.certified then " (certified)"
         else s!" (not certified: {v.mappingAssurance.key} mapping)")
    | none => "—"
  s!"| `{e.rule.id}` | {cell .real} | {cell .complex} |"

/-- The rows of the layout ordered by stated module, in the order of first appearance. -/
def layoutSections (rows : Array Discovery.LayoutRow) : Array Discovery.LayoutRow := Id.run do
  let mut order : Array Name := #[]
  let mut groups : Std.HashMap Name (Array Discovery.LayoutRow) := {}
  for r in rows do
    unless groups.contains r.statedModule do order := order.push r.statedModule
    groups := groups.insert r.statedModule ((groups.getD r.statedModule #[]).push r)
  return order.flatMap fun m => groups.getD m #[]

/-! ## The rules part -/

/-- `s` with its length, so that a sequence of them can be read in one way only. -/
def lengthPrefixed (s : String) : String := s!"{s.length}:{s}"

/-- An expression as text; different expressions have different texts (the exported JSON is the same for
`a + b` and for a head `arith1#plus`). -/
def injectiveExpressionCode (acc : String) : OSR.Expr → String
  | .var n => acc ++ "v" ++ lengthPrefixed n
  | .int z => acc ++ "i" ++ lengthPrefixed (toString z)
  | .const c => acc ++ "c" ++ lengthPrefixed (reprStr c)
  | .app1 o a => injectiveExpressionCode (acc ++ "1" ++ lengthPrefixed (reprStr o)) a
  | .app2 o a b => injectiveExpressionCode (injectiveExpressionCode (acc ++ "2" ++ lengthPrefixed (reprStr o)) a) b
  | .pow a b => injectiveExpressionCode (injectiveExpressionCode (acc ++ "p") a) b
  | .nil => acc ++ "n"
  | .cons a as => injectiveExpressionCode (injectiveExpressionCode (acc ++ "l") a) as
  | .head s as => injectiveExpressionCode (acc ++ "h" ++ lengthPrefixed s.uri) as
  | .fn f as => injectiveExpressionCode (acc ++ "f" ++ lengthPrefixed f) as
  | .bind s x bs as => injectiveExpressionCode (injectiveExpressionCode (acc ++ "b" ++ lengthPrefixed s.uri ++ lengthPrefixed x) bs) as

/-- What a rule's conformance cases depend on besides the rules they are rewritten with. -/
def ruleIntegrandCode (r : Calculus.CalculusRule) : String := injectiveExpressionCode (lengthPrefixed r.x) r.body

/-- What `CalculusRule.apply?` reads of a rule.  Only a rule with a v1 proof is applied: nothing for the others. -/
def rewriteRelevantRuleCode (r : Calculus.CalculusRule) : String :=
  if r.isV1 then
    injectiveExpressionCode (ruleIntegrandCode r ++ lengthPrefixed (reprStr r.shape) ++ lengthPrefixed (reprStr r.independent) ++
      lengthPrefixed (reprStr r.conditions)) r.result
  else ""

/-- The exported form of a rule gives the rule back.  Returns the largest number of arguments of each symbol. -/
def ruleArities (r : Calculus.CalculusRule) : MetaM (Std.HashMap (String × String) Nat) := do
  if r.headSymbols.isEmpty then return {}
  let j := Json.arr (#[r.patternOpenMathObject.toJson, r.replacementOpenMathObject.toJson] ++
    ((r.conditions.map conditionJson) ++ r.excluded.map (awayFromZerosJson r.x) ++ offCutJson r false (principalValues := true)).toArray)
  let std := standardForm j
  unless ofStandardForm std == j do
    throwError "{r.id}: the exported form of a sum or a derivative does not give the rule back"
  return OSRText.addMaximalArities {} std

/-- The members of a rule's object before and after `findings`, without `verification` and `findings`, which
are in the status part.  `thin` and `last`: `exportedSymbols`, `renderElement`. -/
def ruleMembers (build : BuildInfo) (r : Calculus.CalculusRule) (thin last : Bool) : MetaM (List String) := do
  let e : Calculus.CalculusCatalogEntry := { rule := r, ruleDecl := .anonymous, proofs := [], findings := [] }
  let some ms := OSRText.renderedMembersIfMultiline? 2 (if last then 2 else 1) (OSRText.constantApplicationsToSymbols (calculusRuleJson build e [] (thin := thin) (principalValues := true)))
    | throwError "{r.id}: the object of the rule fits on one line"
  let text (p : String → Bool) := ",\n   ".intercalate ((ms.filter (p ·.1)).toList.map (·.2))
  return [text fun k => "findings" < k && k != "verification", text (· < "findings")]

/-- A rule in the rules part.  The fields: identifier, `ruleIntegrandCode`, `rewriteRelevantRuleCode`, symbols, symbols if thin, arities
(`uri n`), and `ruleMembers`; the latter also if thin (empty if the rule has no branch cuts over ℝ), and both as the
last rule of the file (empty unless it is the last of its section). -/
def ruleRecord (build : BuildInfo) (r : Calculus.CalculusRule) (last : Bool) : MetaM String := do
  let cut := !r.offCutReal.isEmpty
  let syms (thin : Bool) := " ".intercalate ((exportedSymbols r thin (principalValues := true)).map (·.uri))
  let arities := (← ruleArities r).toList.map fun ((cd, name), n) => s!"{OpenMathSymbol.uri ⟨cd, name⟩} {n}"
  let part (thin last want : Bool) := if want then ruleMembers build r thin last else pure ["", ""]
  joinFields ([r.id, ruleIntegrandCode r, rewriteRelevantRuleCode r, syms false, syms true, "\n".intercalate (arities.mergeSort (· ≤ ·))] ++
    (← part false false true) ++ (← part true false cut) ++ (← part false true last) ++
    (← part true true (cut && last)))

/-! ## The status part -/

/-- A rule in the status part.  The fields: identifier, whether what it leaves out over ℝ is thin, whether the
reference engine applies it (a v1 proof over ℝ), the members `verification` and `findings`, `calculusStatusCounts`, its
row in the report, its findings there (empty if there are none), and its fractional-power record: as an element, as the
last one, `fractionalPowerStatusCounts`, and its row (all empty if there is none). -/
def statusRecord (build : BuildInfo) (env : Environment) (d : Discovery.DiscoveredRule) : MetaM String := do
  checkIntegrationRule d.rule
  let e := calculusEntryOfDiscovered d
  let vs := integrationVerifications d
  let member (k : String) (j : Json) := OSRText.renderMember "" 3 1 k (OSRText.constantApplicationsToSymbols j)
  let counts (a : Array Nat) := " ".intercalate (a.toList.map toString)
  let flag (b : Bool) := if b then "1" else "0"
  let frac := match fractionalPowerEntry? d with
    | none => ["", "", "", ""]
    | some (f, vs) =>
      let j := fractionalRecordJson build env f vs
      [renderElement j, renderElement j (last := true), counts (fractionalPowerStatusCounts [vs]), fractionalPowerReportRow f vs]
  joinFields ([d.rule.id, flag d.offCutThin, flag (e.proofs.lookup .real).isSome,
    member "verification" (.arr (vs.map (discoveredVerificationJson build env)).toArray),
    member "findings" (jsonStringArray e.findings), counts (calculusStatusCounts [vs]), calculusReportRow e vs,
    if e.findings.isEmpty then "" else calculusFinding e] ++ frac)

/-! ## The cases part -/

/-- The two conformance cases of a rule, each with the first rule of `index` that applies. -/
def caseRecord (index : RuleIndex) (r : Calculus.CalculusRule) : MetaM String :=
  let e : Calculus.CalculusCatalogEntry := { rule := r, ruleDecl := .anonymous, proofs := [], findings := [] }
  let case (s : String × Calculus.CalculusTerm) := renderElement (calculusConformanceCaseJson s.1 s.2 (index.rewrite s.2))
  joinFields [r.id, case (patternSeed e), case (renamedSeed e)]

/-- The cases of no rule: each as an element, and as the last one. -/
def extraCaseRecords (index : RuleIndex) : MetaM (List String) :=
  integrationExtraSeeds.mapM fun (name, t) =>
    let j := calculusConformanceCaseJson name t (index.rewrite t)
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
    if info.type.isConstOf ``HeadSemantics then names := names.push s!"head {n}"
    else if info.type.isConstOf ``Calculus.CalculusRule then names := names.push s!"rule {n}"
    else if last == "heads" || last.endsWith "_real" || last.endsWith "_complex" ||
        last.endsWith "_with_heads" || last.endsWith "_integer_exponents" ||
        last.endsWith "_no_common_real_domain" then
      names := names.push s!"name {n}"
  joinFields [toString mod, " ".intercalate (data.imports.toList.map (toString ·.module)),
    "\n".intercalate names.toList]

end OSRExport
