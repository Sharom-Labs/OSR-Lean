import OSR.FractionalPower.Entry
import OSR.HeadSemantics
import OSRExport.CalculusRuleSets
import OSRExport.LogicRuleSet
import OSRExport.RuleSets
import OSRExport.SettledHeads
import OSRText.Table

/-!
# The catalogue rule sets, the registry, and what surrounds the Integration rules

Everything the export writes apart from the sections of the Integration set: the registry, the rule sets with a
catalogue (trigonometry, algebra, logic, calculus), the symbol table's entries, and the Integration files
without their rules.  `writeBaseExportFiles` audits and writes it as one part (`scripts/export_parts.py`).
-/

open Lean Meta OSR OSR.Export

namespace OSRExport

/-! ### Symbol table entries of the heads

A reader rejects a rule set if a rule uses a symbol its table lacks, so the table lists the heads
(`OSR/Heads/`) next to the registry's symbols. -/

/-- The declared heads (constants of type `HeadSemantics` in `OSR.Heads`) with their symbols. -/
def headDeclarations : MetaM (List (OpenMathSymbol × Name)) := do
  let env ← getEnv
  let decls := env.constants.fold (init := []) fun ds n info =>
    if info.type.isConstOf ``HeadSemantics && (`OSR.Heads).isPrefixOf n then n :: ds else ds
  decls.filterMapM fun n => do
    let s ← whnf (mkApp (mkConst ``HeadSemantics.sym) (mkConst n))
    unless s.isAppOfArity ``OpenMathSymbol.mk 2 do return none
    let .lit (.strVal cd) ← whnf (s.getArg! 0) | return none
    let .lit (.strVal name) ← whnf (s.getArg! 1) | return none
    return some (⟨cd, name⟩, n)

/-- Check the settled heads (`OSRExport/SettledHeads.lean`): each is a declared head with a meaning in
its domains, has one entry for each domain, and its obligations are theorems.  Every other head has an open question. -/
def auditSettledHeads : MetaM Unit := do
  let heads ← headDeclarations
  for h in OSRExport.settledHeads do
    for d in h.domains do
      if (OSRExport.settledHeads.filter fun g => g.symbol == h.symbol && g.domains.contains d).length != 1 then
        throwError "settled heads: duplicate entry for {h.symbol.uri} ({d.key})"
    let some decl := heads.lookup h.symbol | throwError "settled heads: {h.symbol.uri} is not a head"
    for d in h.domains do
      let field := if d == .real then ``HeadSemantics.real else ``HeadSemantics.complex
      unless (← whnf (mkApp (mkConst field) (mkConst decl))).isAppOf ``Option.some do
        throwError "settled heads: {h.symbol.uri} has no meaning ({d.key})"
    h.obligations.forM auditObligation
  for (s, decl) in heads do
    for (d, field) in [(Domain.complex, ``HeadSemantics.complex), (.real, ``HeadSemantics.real)] do
      if (← whnf (mkApp (mkConst field) (mkConst decl))).isAppOf ``Option.some then
        if (OSRExport.settled? s d).isSome != (openQuestionsAbout s d).isEmpty then
          throwError "settled heads: {s.uri} ({d.key}) needs an entry in `settledHeads` or an open \
            question, and not both"

/-- The table entry of a head: its declaration, its documentation as the definition, and in each
domain where it has a meaning the evidence for it (`OSRExport/SettledHeads.lean`), or the assurance
`provisional`. -/
def headEntry (s : OpenMathSymbol) (decl : Name) (arity : Nat) : MetaM SymbolEntry := do
  let env ← getEnv
  let some mod := Discovery.declaringModule? env decl | throwError "{decl} is not in a module"
  let doc := Discovery.trimWhitespace ((← findDocString? env decl).getD "")
  let about := ((getModuleDoc? env mod).getD #[]).toList.map (Discovery.trimWhitespace ·.doc)
  let text := "\n\n".intercalate ((doc :: about).filter (!·.isEmpty))
  if text.isEmpty then throwError "{decl}: a head needs a docstring; it is exported as its definition"
  let mut out := []
  for (dom, field) in [(Domain.complex, ``HeadSemantics.complex), (.real, ``HeadSemantics.real)] do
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
               unresolved := openQuestionsAbout s dom } :: out
  return { symbol := s, arity,
           fragment := "a symbol with an OSR meaning of its own; the arity is the largest number \
             of arguments in this rule set", interpretations := out }

/-! ## The files of the Integration set without their rules -/

/-- The extension's semantics, as exported. -/
def fractionalPowerSemanticsJson : Json := Json.mkObj [
  ("id", jsonString FractionalPower.extensionId),
  ("extends", jsonString formatVersion),
  ("symbol", jsonString powerSymbol.uri),
  ("real", jsonString "u^p is Real.rpow u p, defined where u > 0, or u ≠ 0 and p is an integer; where p is a closed expression with an integer value k, also as in v1 (k ≥ 0 or u ≠ 0)"),
  ("complex", jsonString "u^p is the principal Complex.cpow u p. A constant under a root or a power takes its principal value: √u is defined for every constant u, and u^p for every constant u ≠ 0. Where u varies with the bound variable, u is in Complex.slitPlane, or u ≠ 0 and p is an integer. Where p is a closed expression with an integer value k, also as in v1 (k ≥ 0 or u ≠ 0)"),
  ("other_symbols", jsonString "as in v1"),
  ("statement", jsonString "OSR.Calculus.CalculusRule.HoldsForAllExponents: the v1 statement of the rule's shape with OSR.FractionalPower.evalWithPowers in place of OSR.eval, and in place of OSR.Defined over R DefinedWithPowers, over C HasValueOffCuts"),
  ("v1_records", jsonString "unchanged; a record here is separate evidence for the same rule under the extension"),
  ("reference", jsonString "OSR.FractionalPower in OpenSymbolicRules/Lean (OSR/FractionalPower/Semantics.lean and OSR/FractionalPower/PrincipalValues/Statement.lean)")]

/-- The extension's file of `n` records, with the counts of `fractionalPowerStatusCounts` and `records` as its
records. -/
def fractionalPowerRecordsJson (build : BuildInfo) (n : Nat) (c : Array Nat) (records : Array Json) :
    Json :=
  let dom (o : Nat) := Json.mkObj [
    ("proved", toJson (c.getD (o) 0)),
    ("counterexample", toJson (c.getD (o + 1) 0)),
    ("certified", toJson (c.getD (o + 2) 0))]
  Json.mkObj [
    ("osr_format", jsonString formatVersion),
    ("extension", fractionalPowerSemanticsJson),
    ("ruleset", jsonString "integration"),
    ("rules_file", jsonString "integration.osr.json"),
    ("build", Json.mkObj [
      ("generator", jsonString "OpenSymbolicRules/Lean scripts/Export.lean"),
      ("lean_toolchain", jsonString build.leanToolchain),
      ("mathlib_revision", jsonString build.mathlibRevision),
      ("source_digest", jsonString s!"sha256:{build.sourceDigest}")]),
    ("metrics", Json.mkObj [("records", toJson n),
      ("real", dom 0), ("complex", dom 3)]),
    ("records", Json.arr records)]

/-- The extension's Markdown report (`rows` from `fractionalPowerReportRow`). -/
def fractionalPowerReportMarkdown (build : BuildInfo) (n : Nat) (c : Array Nat) (rows : List String) : String :=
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
def arityPlaceholder : Nat := 99999

/-- The symbol table's entries, as fields: the symbol, how its entry is to be used, and its text (as an element
of the table, and as the last one).  The use is `table`, `head` (`arityPlaceholder` stands for the arity), or `error`, with
the reason instead of the text: an error only if a rule uses the symbol. -/
def symbolRecords : MetaM (List String) := do
  let heads ← headDeclarations
  let own := [awayFromZerosSymbol, offCutRealSymbol, offCutRealThinSymbol, offCutComplexSymbol,
    integerIntervalSymbol]
  let syms := (own ++ Registry.entries.map (·.symbol) ++ heads.map (·.1)).eraseDups
  syms.mapM fun s => do
    let record (use : String) (e : SymbolEntry) :=
      let j := symbolJson e
      joinFields [s.uri, use, OSRText.renderAt "" 2 1 j, OSRText.renderAt "" 2 2 j]
    if let some e := symbolTableEntry? s then return ← record "table" e
    let failed (m : String) := joinFields [s.uri, "error", m, m]
    match heads.filter (·.1 == s) with
    | [(_, decl)] =>
      try record "head" (← headEntry s decl arityPlaceholder)
      catch e => failed (← e.toMessageData.toString)
    | ds => failed s!"{s.uri} is the symbol of several heads: {ds.map (·.2)}"

/-- Stands for elements that `scripts/export_parts.py` puts in: an array of two strings too long for a line. -/
def arrayElementsPlaceholder (what : String) : Array Json :=
  #[jsonString (s!"@@{what}@@".pushn 'A' 96), jsonString (s!"@@{what}@@".pushn 'B' 96)]

/-- Audit the registry, the settled heads, and the rule sets with a catalogue, and write their files, the symbol
table's entries, and the files of the Integration set without their elements to `outDir`.  In the latter,
numbers from 99901 stand for the counts. -/
def writeBaseExportFiles (evalRule : Name → MetaM Rule) (evalBRule : Name → MetaM Logic.BooleanRule)
    (evalCRule : Name → MetaM Calculus.CalculusRule) (outDir : String) (build : BuildInfo) : MetaM Unit := do
  auditRegistry
  auditSettledHeads
  IO.FS.createDirAll (outDir ++ "/files/conformance")
  let files := outDir ++ "/files"
  let registry := Json.mkObj [
    ("osr_format", Json.str formatVersion),
    ("cdbase", Json.str OpenMathSymbol.cdbase),
    ("symbols", Json.arr (Registry.entries.map symbolJson).toArray)]
  IO.FS.writeFile (files ++ "/registry.json") (registry.pretty ++ "\n")
  for rs in ruleSets do
    let n ← exportRuleSet evalRule files build rs
    logInfo m!"audited {n} {rs.name} rules"
  logInfo m!"audited {← exportLogic evalBRule files build} logic rules"
  logInfo m!"audited {← exportCalculusRuleSet evalCRule files build calculusRuleSet} calculus rules"
  IO.FS.writeFile (outDir ++ "/symbols") (recordSeparator.intercalate (← symbolRecords))
  -- The files of the Integration set.
  let cs := { integrationRuleSet with notMigrated := ← readNotMigrated "data/not-migrated.tsv" }
  let shell (name text : String) := IO.FS.writeFile (outDir ++ "/shell." ++ name) (text ++ "\n")
  let shellMd (name text : String) := IO.FS.writeFile (outDir ++ "/shell." ++ name) text
  let n := 99901
  let counts (from_ k : Nat) := (Array.range k).map (from_ + ·)
  shell "osr.json" (calculusRuleSetJson cs build (arrayElementsPlaceholder "ids") (arrayElementsPlaceholder "symbols")
    (arrayElementsPlaceholder "rules")).pretty
  shell "report.json" (calculusReportJson cs build n 99902 (counts 99904 12) 99903).pretty
  shellMd "report.md" (calculusReportMarkdown cs build n (counts 99904 12) ["@@rows@@"] ["@@findings@@"] 99903)
  shell "cases.json" (calculusConformanceFileJson cs build (arrayElementsPlaceholder "cases")).pretty
  shell "fractional.json" (fractionalPowerRecordsJson build n (counts 99904 6) (arrayElementsPlaceholder "records")).pretty
  shellMd "fractional.report.md" (fractionalPowerReportMarkdown build n (counts 99904 6) ["@@rows@@"])

end OSRExport
