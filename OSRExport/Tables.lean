import OSRExport.Discovery
import OSRText.Table

/-!
# Reading the tables of the rules

`data/layout-v2.tsv`, `data/rule-notes.tsv`, `data/no-instance.tsv`, and `data/no-common-domain.tsv`, for
`OSRExport/Discovery.lean`.  They are read with the compiled code of `OSRText`, which only Lake links; the checks of a
hand-in (`scripts/check_mine.py`) use the discovery without this file, so that Loial can run them.
-/

open Lean OSR OSR.Export

namespace OSRExport.Discovery

/-- Parse the layout file: `#` lines are comments, the first other line is the header. -/
def parseLayout (text : String) : Except String (Array LayoutRow) := do
  match (OSRText.tableRows text).toList with
  | [] => throw "layout: empty file"
  | hdr :: rest =>
    unless hdr.toList == layoutColumns do throw s!"layout: header is {hdr}, expected {layoutColumns}"
    let mut out := #[]
    let mut seen : Std.HashSet String := {}
    for cells in rest do
      match cells with
      | #[id, sec, st, pf, decl, thms] =>
        if seen.contains id then throw s!"layout: rule {id} is placed twice"
        seen := seen.insert id
        out := out.push { id, sec, statedModule := st.toName, proofsModule := pf.toName,
                          ruleDecl := decl.toName,
                          theorems := ((thms.splitOn " ").filter (!·.isEmpty)).map String.toName }
      | _ => throw s!"layout: a row has {cells.size} fields, expected {layoutColumns.length}: {cells}"
    return out

def readLayout (path : System.FilePath) : IO (Array LayoutRow) := do
  IO.ofExcept <| (parseLayout (← IO.FS.readFile path)).mapError IO.userError

/-- Parse the notes file (format in `scripts/rule_notes.py`): the notes of each rule id. -/
def parseNotes (text : String) : Except String (Std.HashMap String (List String)) := do
  let rows := OSRText.tableRows text
  let mut shared : Std.HashMap String String := {}
  for row in rows do
    if let some head := row[0]? then
      if head.startsWith "=" then
        let #[_, t] := row | throw s!"notes: a shared text needs two columns: {row}"
        if let some old := shared[head]? then
          unless old == t do throw s!"notes: {head} defines two different notes"
        shared := shared.insert head t
  let mut out : Std.HashMap String (List String) := {}
  for row in rows do
    if let head :: cells := row.toList then
      unless head.startsWith "=" do
        if out.contains head then throw s!"notes: rule {head} is listed twice"
        out := out.insert head (← cells.mapM fun c =>
          if c.startsWith "=" then
            match shared.get? c with
            | some t => pure t
            | none => throw s!"notes: {head} uses undefined text {c}"
          else pure c)
  return out

/-- Parse `data/no-instance.tsv` (id, domain, reason): the domains where a rule has no instance, so
that a proof there would be vacuous.  `data/no-common-domain.tsv` has the same format. -/
def parseNoInstance (text : String) : Except String (Std.HashMap String (List Domain)) := do
  let mut out : Std.HashMap String (List Domain) := {}
  for row in (OSRText.tableRows text).toList.drop 1 do
    let #[id, dom, why] := row | throw s!"no-instance: expected three columns: {row}"
    if why.isEmpty then throw s!"no-instance: {id} has no reason"
    let some d := [Domain.real, .complex].find? (·.key == dom)
      | throw s!"no-instance: unknown domain {dom}"
    out := out.insert id (d :: out.getD id [])
  return out

end OSRExport.Discovery
