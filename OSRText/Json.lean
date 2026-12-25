import Lean.Data.Json.Printer
import Std.Data.TreeMap.Raw.AdditionalOperations

/-!
# Writing the exported JSON

The exporter runs in Lean's interpreter, because its other modules import Mathlib.  What it does with every
node of the exported JSON is here, in a module that imports core Lean only: Lake compiles it to a library
(`precompileModules` in `lakefile.toml`), which `scripts/export.py` loads.  Without the library the exporter
interprets this code, slower and with the same result.

`renderAt` writes the text of `Json.pretty` without building a `Std.Format`: `OSRTest/ExportText.lean`
compares the two.
-/

namespace OSRText

open Lean

/-- A head without arguments (`nums1#i`) in the standard encoding of a constant: the symbol itself,
not an application to no arguments. -/
partial def constantApplicationsToSymbols : Json → Json
  | .arr a => .arr (a.map constantApplicationsToSymbols)
  | j@(.obj o) =>
    if j.getObjValD "kind" == Json.str "OMA" && j.getObjValD "arguments" matches .arr #[] &&
        (j.getObjValD "applicant").getObjValD "kind" == Json.str "OMS" then j.getObjValD "applicant"
    else .obj (o.map fun _ v => constantApplicationsToSymbols v)
  | j => j

/-- The width of `j` on one line taken off `room`; `none` if it does not fit. -/
partial def remainingWidthOnOneLine? (j : Json) (room : Nat) : Option Nat :=
  let take (n room : Nat) : Option Nat := if n ≤ room then some (room - n) else none
  match j with
  | .null => take 4 room
  | .bool b => take (if b then 4 else 5) room
  | .num n => take n.toString.length room
  | .str s => take (Json.renderString s).length room
  | .arr a => do
    -- Two brackets, and a comma and a space between the elements.
    let mut room ← take (2 + 2 * (a.size - 1)) room
    for x in a do room ← remainingWidthOnOneLine? x room
    return room
  | .obj o => do
    let mut room ← take (2 + 2 * (o.size - 1)) room
    for (k, x) in o do
      room ← take ((Json.renderString k).length + 2) room
      room ← remainingWidthOnOneLine? x room
    return room

/-- `j` on one line, after `acc`. -/
partial def renderOnOneLine (acc : String) : Json → String
  | .null => acc ++ "null"
  | .bool b => acc ++ (if b then "true" else "false")
  | .num n => acc ++ n.toString
  | .str s => Json.renderString s acc
  | .arr a => (a.foldl (init := (acc ++ "[", true)) fun (acc, first) x =>
      (renderOnOneLine (if first then acc else acc ++ ", ") x, false)).1 ++ "]"
  | .obj o => (o.foldr (init := (acc ++ "{", true)) fun k x (acc, first) =>
      (renderOnOneLine (Json.renderString k (if first then acc else acc ++ ", ") ++ ": ") x, false)).1 ++ "}"

def newLine (acc : String) (indent : Nat) : String := (acc.push '\n').pushn ' ' indent

/-- The line width of `Json.pretty`. -/
def lineWidth : Nat := 80

mutual

/-- `j` after `acc` as `Json.pretty` lays it out at column `column`, which is also the indentation, with
`trail` characters after it on its last line. -/
partial def renderAt (acc : String) (column trail : Nat) (j : Json) : String :=
  match j with
  | .arr a =>
    if (remainingWidthOnOneLine? j (lineWidth - column - trail)).isSome then renderOnOneLine acc j else Id.run do
      let mut acc := acc.push '['
      for h : i in [0:a.size] do
        if i > 0 then acc := newLine (acc.push ',') (column + 1)
        acc := renderAt acc (column + 1) (if i + 1 < a.size then 1 else trail + 1) a[i]
      return acc.push ']'
  | .obj o =>
    if (remainingWidthOnOneLine? j (lineWidth - column - trail)).isSome then renderOnOneLine acc j else
      let (acc, _) := o.foldr (init := (acc.push '{', 0)) fun k x (acc, i) =>
        let acc := if i > 0 then newLine (acc.push ',') (column + 1) else acc
        (renderMember acc (column + 1) (if i + 1 < o.size then 1 else trail + 1) k x, i + 1)
      acc.push '}'
  | _ => renderOnOneLine acc j

/-- The member `k: x` of an object that takes several lines, in the same way. -/
partial def renderMember (acc : String) (column trail : Nat) (k : String) (x : Json) : String :=
  let key := Json.renderString k
  let acc := (acc ++ key).push ':'
  if (remainingWidthOnOneLine? x (lineWidth - column - trail - (key.length + 2))).isSome then renderOnOneLine (acc.push ' ') x
  else renderAt (newLine acc column) column trail x

end

/-- The members of an object in the order of its text, each as `renderAt` writes it at column `column` with
`trail` characters after the object; `none` if the object fits on one line or is no object. -/
def renderedMembersIfMultiline? (column trail : Nat) (j : Json) : Option (Array (String × String)) :=
  match j with
  | .obj o =>
    if (remainingWidthOnOneLine? j (lineWidth - column - trail)).isSome then none else
      some (o.foldr (init := #[]) fun k x out =>
        out.push (k, renderMember "" (column + 1) (if out.size + 1 < o.size then 1 else trail + 1) k x))
  | _ => none

/-- `Json.pretty`. -/
def pretty (j : Json) : String := renderAt "" 0 0 j

/-- The character that separates the fields of a record in a part of the export, and the one between records.
JSON escapes both. -/
def fieldSeparator : Char := '\x1f'
def recordSeparator : Char := '\x1e'

/-- The fields with the separator between them; `none` if one of them has a separator in it. -/
def joinFields? (fields : List String) : Option String :=
  let clean (s : String) : Bool := Id.run do
    let bytes := s.toUTF8
    for b in bytes do
      if b == 0x1f || b == 0x1e then return false
    return true
  if fields.all clean then some (fieldSeparator.toString.intercalate fields) else none

end OSRText
