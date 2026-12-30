import OSRExport.Catalogues
import OSRExport.Integration
import OSRExport.Tables
import OSRExport.VariantCoverage
import OSRExport.ExactConditionRange

/-!
# Writing the parts that `scripts/export.py` asks for

The request is a file with one line per part, cells separated by tabs:

| Line | |
|---|---|
| `base DIR` | `writeBaseExportFiles` |
| `names MODULE …` | `moduleRecord` of each module, to `OUT/names` |
| `rules MODULE FILE`, `status MODULE FILE`, `cases MODULE FILE` | a part of the section with this stated module |
| `extras FILE` | the conformance cases of no rule |
| `engine ID …` | the rules that the conformance cases are rewritten with, in this order |
| `engine-of-status FILE` | instead: the rules with a v1 proof over ℝ among those of the `status` lines, in their order; their identifiers go to the file |

The tables in `data/` are read and checked whole at every request.
-/

open Lean Meta OSR OSR.Export

namespace OSRExport

/-- The rows of the layout with what the other tables say about them. -/
def readLayoutRowsWithNotes : IO (Array Discovery.LayoutRow) := do
  let read (f : String) : IO String := IO.FS.readFile f
  let get {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
  let path := (← IO.getEnv "OSR_LAYOUT").getD "data/layout-v2.tsv"
  let notes ← get (Discovery.parseNotes (← read "data/rule-notes.tsv"))
  let noInstance ← get (Discovery.parseNoInstance (← read "data/no-instance.tsv"))
  let noCommonDomain ← get (Discovery.parseNoInstance (← read "data/no-common-domain.tsv"))
  let _ ← readNotMigrated "data/not-migrated.tsv"
  let rows ← get (Discovery.attachNotes (← Discovery.readLayout path) notes)
  get ((Discovery.attachNoInstance rows noInstance).bind (Discovery.attachNoCommonDomain · noCommonDomain))

/-- Write the parts of a request.  The evaluators run a declaration's compiled code; `scripts/Export.lean` has
them, because they are `unsafe`. -/
def runRequest (evalRule : Name → MetaM Rule) (evalBRule : Name → MetaM Logic.BooleanRule)
    (evalCRule : Name → MetaM Calculus.CalculusRule)
    (discover : Discovery.LayoutRow → MetaM Discovery.DiscoveredRule) : MetaM Unit := do
  let env ← getEnv
  let get (v : String) : MetaM String := do
    let some x ← IO.getEnv v | throwError "{v} is not set"
    return x
  let lines := OSRText.tableRows (← IO.FS.readFile s!"{← get "OSR_OUT_DIR"}/request")
  let build : BuildInfo :=
    { leanToolchain := (← IO.FS.readFile "lean-toolchain").replace "\n" "",
      mathlibRevision := ← mathlibRevision, sourceDigest := ← get "OSR_SOURCE_DIGEST" }
  let start ← IO.monoMsNow
  let mut sections : Std.HashMap Name (Array Discovery.LayoutRow) := {}
  let rows ← readLayoutRowsWithNotes
  let exactRanges := exactConditionRanges (← IO.FS.readFile "data/condition-ranges.tsv")
  let writtenSources := (OSRText.tableRows (← IO.FS.readFile "data/variant-coverage-sources.tsv")).map (·[0]!)
  let byDecl := rows.foldl (fun (m : Std.HashMap Name Discovery.LayoutRow) r => m.insert r.ruleDecl r) {}
  for r in rows do
    sections := sections.alter r.statedModule fun rs => some ((rs.getD #[]).push r)
  let lineOf (kind : String) := lines.filterMap fun l =>
    if l[0]? == some kind then some (l.extract 1 l.size) else none
  let sectionOf (m : String) : MetaM (Array Discovery.LayoutRow) := do
    let some rs := sections[m.toName]? | throwError "{m} is not a stated module of the layout"
    return rs
  let write (file : String) (records : Array String) :=
    IO.FS.writeFile file (recordSeparator.intercalate records.toList)
  let mut times := #[]
  let mut last := start
  for l in lineOf "base" do writeBaseExportFiles evalRule evalBRule evalCRule l[0]! build
  let now ← IO.monoMsNow; times := times.push ("base", now - last); last := now
  for l in lineOf "names" do write l[0]! (← (l.extract 1 l.size).mapM (moduleRecord env ·.toName))
  let now ← IO.monoMsNow; times := times.push ("names", now - last); last := now
  let mut proved : Std.HashSet String := {}
  for l in lineOf "status" do
    let mut out := #[]
    for row in ← sectionOf l[0]! do
      let d ← withCurrHeartbeats (discover row)
      if d.found.any (·.claim == ⟨.holds, false, .real⟩) then proved := proved.insert row.id
      let receipt ← withCurrHeartbeats (auditVariantCoverage discover byDecl writtenSources d)
      let record ← withCurrHeartbeats (statusRecord build env d)
      let exact ← withCurrHeartbeats (auditExactConditionRanges (exactRanges.getD row.id []) d)
      let sep := OSRText.fieldSeparator.toString
      out := out.push (record ++ sep ++ (Json.arr receipt).compress ++ sep ++ (Json.arr exact).compress)
    write l[1]! out
  let now ← IO.monoMsNow; times := times.push ("status", now - last); last := now
  for l in lineOf "rules" do
    let rs ← sectionOf l[0]!
    write l[1]! (← rs.mapIdxM fun i row => do
      withCurrHeartbeats (ruleRecord build (← evalCRule row.ruleDecl) (i + 1 == rs.size)))
  let now ← IO.monoMsNow; times := times.push ("rules", now - last); last := now
  let caseLines := lineOf "cases"
  let extraLines := lineOf "extras"
  unless caseLines.isEmpty && extraLines.isEmpty do
    let declOf : Std.HashMap String Name := rows.foldl (fun m r => m.insert r.id r.ruleDecl) {}
    let mut ids := (lineOf "engine").flatten
    for ofStatus in lineOf "engine-of-status" do
      for l in lineOf "status" do
        for row in ← sectionOf l[0]! do
          if proved.contains row.id then ids := ids.push row.id
      IO.FS.writeFile ofStatus[0]! ("\n".intercalate ids.toList)
    let engine ← ids.mapM fun i => do
      let some decl := declOf[i]? | throwError "engine: {i} is not in the layout"
      evalCRule decl
    let index := RuleIndex.ofRules engine.toList
    for l in caseLines do
      write l[1]! (← (← sectionOf l[0]!).mapM fun row => do caseRecord index (← evalCRule row.ruleDecl))
    for l in extraLines do write l[0]! (← extraCaseRecords index).toArray
  let now ← IO.monoMsNow; times := times.push ("cases", now - last)
  logInfo m!"parts: {", ".intercalate (times.toList.map fun (k, ms) => s!"{k} {ms / 1000}.{ms % 1000 / 100} s")}"

end OSRExport
