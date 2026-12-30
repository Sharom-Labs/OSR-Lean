{imports}
import Lean

/-! Mathlib's capitalization, checked for every declaration that is written in the modules below.  `check.py` puts in
the imports and the modules.  The rules, and why there is no list of exceptions: `style.py`, which says the same about
the text of a file.  Lean knows what the text does not show: whether a definition is a type, a proposition, or a value,
and which definitions there are for the name of a theorem to mention.

Not checked: the fields and constructors of structures and inductive types, instances (Lean names most of them), and
what Lean generates itself, which has no place in a file. -/

open Lean Meta

namespace OSR.CheckNames

/-- `rubi01_01Rule2` → `rubi0101Rule2`: an underscore between digits is part of a number. -/
def joinDigits (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  for i in [0:cs.size] do
    unless cs[i]! == '_' && 0 < i && i + 1 < cs.size && cs[i - 1]!.isDigit && cs[i + 1]!.isDigit do
      out := out.push cs[i]!
  return out

/-- A definition as the name of a theorem writes it: `HasDerivAt` → `hasDerivAt`, `LEFoo` → `leFoo`. -/
def camel (s : String) : String :=
  let cs := s.toList
  let ups := (cs.takeWhile Char.isUpper).length
  let k := if ups ≤ 1 then ups else
    match cs[ups]? with
    | some c => if c.isDigit || c == '\'' then ups else ups - 1
    | none => ups
  String.ofList ((cs.take k).map Char.toLower ++ cs.drop k)

def hasCapital (s : String) : Bool := s.toList.any Char.isUpper

def startsWithCapital (s : String) : Bool := (s.toList.head?.map Char.isUpper).getD false

def withoutPrimes (s : String) : String := String.ofList (s.toList.reverse.dropWhile (· == '\'')).reverse

inductive Kind where
  | theorem | type | value

def problem (kind : Kind) (constants : Std.HashSet String) (name : String) : Option String :=
  let plain := joinDigits name
  match kind with
  | .theorem => (plain.splitOn "_").findSome? fun part =>
      if (withoutPrimes part).isEmpty then some "has an empty part"
      else if hasCapital part && !constants.contains part && !constants.contains (withoutPrimes part) then
        some s!"`{part}` is not the name of a definition in lowerCamelCase: the name of a theorem is snake_case, and only \
          the names of definitions in it have capitals"
      else none
  | .type =>
      if plain.contains '_' then some "has an underscore, which only the names of theorems have"
      else if startsWithCapital plain then none
      else some "should start with a capital: it is a type or a proposition"
  | .value =>
      if plain.contains '_' then some "has an underscore, which only the names of theorems have"
      else if startsWithCapital plain then some "should start with a small letter: it is neither a type nor a proposition"
      else none

def kindOf (info : ConstantInfo) : MetaM Kind := do
  if info matches .thmInfo _ then return .theorem
  if ← isProp info.type then return .theorem
  -- reducible, so that a set stays a set and does not become a function to propositions
  if ← withReducible <| forallTelescopeReducing info.type fun _ b => return b.isSort then return .type
  return .value

/-- The parts of a theorem's name that `problem` looks up, with and without their primes. -/
def partsWithCapitals (name : String) : List String :=
  ((joinDigits name).splitOn "_").flatMap fun part => if hasCapital part then [part, withoutPrimes part] else []

/-- Those of `asked` that the name of a theorem can mention: the definitions, as it writes them.  A value that Mathlib
itself writes with a capital (`Complex.I`, `Set.Ioo`) keeps it. -/
def constants (ours : Std.HashSet Name) (asked : Std.HashSet String) : MetaM (Std.HashSet String) := do
  let env ← getEnv
  -- Mathlib writes `∉` as `notMem` in theorem names; it is notation, not a declaration.
  let mut out : Std.HashSet String := ({} : Std.HashSet String).insert "notMem"
  if asked.isEmpty then return out
  -- Neither `joinDigits` nor `camel` changes this.  Lean interprets this file, so most of the time would go to them.
  let key (s : String) : String := s.toLower.replace "_" ""
  let keys := asked.fold (fun (out : Std.HashSet String) s => out.insert (key s)) {}
  for (n, info) in env.constants.toList do
    if info matches .thmInfo _ then continue
    if n.isInternalDetail && !isPrivateName n then continue
    let .str _ last := privateToUserName n | continue
    unless keys.contains (key last) do continue
    let last := joinDigits last
    out := out.insert (camel last)
    if asked.contains last && startsWithCapital last && !(info matches .inductInfo _) then
      if let some i := env.getModuleIdxFor? n then
        unless ours.contains env.header.moduleNames[i.toNat]! do
          if (← kindOf info) matches .value then out := out.insert last
  return out

def check (modules : List Name) : MetaM Unit := do
  let env ← getEnv
  let ours := Std.HashSet.ofList modules
  let mut found := #[]
  let mut asked : Std.HashSet String := {}
  let mut wrong := false
  let mut spaces : Std.HashSet Name := {}
  for (n, info) in env.constants.toList do
    -- without modules, the declarations of this file: `test_names.py` uses that
    let here := match env.getModuleIdxFor? n with
      | some i => ours.contains env.header.moduleNames[i.toNat]!
      | none => modules.isEmpty
    unless here do continue
    let user := privateToUserName n
    if user.isInternalDetail || info matches .ctorInfo _ || info matches .recInfo _ || env.isProjectionFn n then continue
    if ← isInstance n then continue
    if info.type.isConstOf ``ParserDescr || info.type.isConstOf ``TrailingParserDescr then continue  -- of `syntax`
    let some _ ← findDeclarationRangesCore? n | continue
    let .str space last := user | continue
    let kind ← kindOf info
    found := found.push (user, last, kind)
    if kind matches .theorem then asked := asked.insertMany (partsWithCapitals last)
    let mut s := space
    while !s.isAnonymous && !spaces.contains s do
      spaces := spaces.insert s
      let .str up part := s | break
      unless startsWithCapital part && !(joinDigits part).contains '_' do
        unless env.contains s || env.contains (mkPrivateName env s) do
          logError m!"{user}: the namespace {s} is not in PascalCase, and there is no declaration with that name"
          wrong := true
      s := up
  let known ← constants ours asked
  for (user, last, kind) in found do
    if let some p := problem kind known last then
      logError m!"{user}: {p}"
      wrong := true
  -- `check.py` reads from this that Lean got as far as here
  if wrong then logError m!"{found.size} names checked, and some are wrong"
  else logInfo m!"{found.size} names checked"

/-- Read the module names from a string rather than elaborating a list with thousands of quoted names. -/
def moduleNames (text : String) : List Name :=
  ((text.splitOn "\n").filter (· != "")).map fun line =>
    (line.splitOn ".").foldl Name.str Name.anonymous

end OSR.CheckNames

-- Match the project setting: `lake lean` does not inherit the library options.
set_option maxRecDepth 2000 in
run_meta OSR.CheckNames.check (OSR.CheckNames.moduleNames "{modules}")
