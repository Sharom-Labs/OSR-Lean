import Lean

/-! What compiled modules need from other modules (`scripts/fix_imports.py` decides what to import).

    facts REQUEST.json          (compiled by scripts/fix_imports.py; `lean --run Facts.lean` works too)

The request has `path`: the folders with compiled modules; `modules`: the name of each module to
examine, its `.ilean` file, and, if it is not in `path`, its other compiled files; `load`: more modules
to read; `namespaces`: names whose modules are wanted; and `near`: beginnings of names.  The answer goes
to standard output, one JSON object per line: `module` (a module with its imports, after those that it
imports), `namespacesOf`, one `needsOf` per module to examine, and `near` (the declarations whose last
part begins like that, and their modules).

It reads the compiled files as they are, and never builds the environment that Lean needs to elaborate a
file.  That takes a tenth of the time.

The rules are those of `lake shake` (Lake/CLI/Shake.lean): the constants in the types and values of a
module's declarations, and what the elaborator noted with `recordExtraModUse` (syntax, tactics, simp
sets).  A use counts as public if importing modules can see it: a type, or the body of an exposed
definition.  Two rules are added:

- The names that the source mentions (the `.ilean` file lists them for editors).  A simp lemma that did
  nothing leaves no trace in the proof, but Lean stops if it doesn't know the name.
- The names inside a macro's quotation.  Lean resolves them when it compiles the macro, and if the module
  that declares them is missing, it says nothing; the macro then fails where it is used. -/

open Lean

structure Request where
  path : Array System.FilePath
  modules : Array (Name × System.FilePath × Array (Array System.FilePath))
  load : Array Name
  namespaces : Array Name
  near : Array String
deriving FromJson

/-- The kinds of a need, as in `Lake.Shake.NeedsKind`: for importing modules too, and at compile time. -/
structure Kind where
  pub : Bool
  comptime : Bool
deriving BEq, Hashable

def Kind.text (k : Kind) : String :=
  match k.comptime, k.pub with
  | false, true => "public" | false, false => "private" | true, true => "public meta" | true, false => "meta"

def text (n : Name) : String := n.toString (escape := false)

/-! ### Compiled files -/

/-- A module as its files have it: what importing modules see, and everything. -/
structure Compiled where
  name : Name
  file : System.FilePath
  parts : Array System.FilePath  -- not empty if the module is not in `path`
  shown : ModuleData
deriving Inhabited

/-- The entries of an extension of Lean in a compiled file. -/
def entries (d : ModuleData) (ext : Name) : Array EnvExtensionEntry :=
  ((d.entries.find? (privateToUserName ·.1 == ext)).map (·.2)).getD #[]

unsafe def entriesOf (α : Type) (d : ModuleData) (ext : Name) : Array α := unsafeCast (entries d ext)

/-- All that a module has, with its proofs. -/
def Compiled.full (m : Compiled) : IO ModuleData := do
  if !m.shown.isModule then return m.shown
  let parts := if m.parts.isEmpty then
      #[m.file, m.file.addExtension "server", m.file.addExtension "private"]
    else m.parts
  return ((← readModuleDataParts parts).back?.map (·.1)).getD m.shown

/-- The folder with the compiled files of a library, by the first part of the module names. -/
def folderOf (path : Array System.FilePath) (root : String) : IO System.FilePath := do
  for p in path do
    if (← (p / root).isDir) || (← (p / s!"{root}.olean").pathExists) then return p
  throw <| .userError s!"no compiled files of {root}"

/-- The modules `todo` and all that they import, each after its imports. -/
partial def readAll (request : Request) : IO (Array Compiled × Std.HashMap Name Nat) := do
  let given : Std.HashMap Name (Array System.FilePath) := .ofList <| request.modules.toList.filterMap fun (n, _, fs) =>
    fs[0]?.map (n, ·)
  let mut folders : Std.HashMap Name System.FilePath := {}
  let mut out : Array Compiled := #[]
  let mut index : Std.HashMap Name Nat := {}
  let mut begun : Std.HashSet Name := {}
  let mut stack : Array (Name × Option Compiled) := (request.load ++ request.modules.map (·.1)).reverse.map ((·, none))
  while !stack.isEmpty do
    let (n, m?) := stack.back!
    stack := stack.pop
    if let some m := m? then
      index := index.insert n out.size
      out := out.push m
      continue
    if begun.contains n then continue
    begun := begun.insert n
    let parts := given.getD n #[]
    let mut file := parts.getD 0 ""
    if parts.isEmpty then
      let root := n.getRoot
      if !folders.contains root then folders := folders.insert root (← folderOf request.path (text root))
      file := modToFilePath folders[root]! n "olean"
    let (shown, _) ← readModuleData file
    stack := stack.push (n, some { name := n, file, parts, shown })
    for i in shown.imports.reverse do
      unless begun.contains i.module do stack := stack.push (i.module, none)
  return (out, index)

/-! ### Names -/

/-- The endings of the names that Lean makes from the name of a declaration when it needs them. -/
def isMade (s : String) : Bool :=
  ["eq_def", "eq_unfold", "unfold", "congr_simp", "hinj", "splitter", "else_eq", "induct", "induct_unfolding",
    "mutual_induct", "mutual_induct_unfolding", "fun_cases", "fun_cases_unfolding", "fixpoint_induct",
    "partial_correctness"].contains s ||
  ["eq_", "hcongr_", "congr_eq_"].any fun p => s.startsWith p && (s.drop p.length).isNat

/-- `n` and the names that it can be about. -/
partial def candidates (n : Name) : List Name :=
  match n with
  | .str p s => if s.startsWith "_simp_" || isMade s || s.startsWith "match_" || s == "_unsafe_rec" then n :: candidates p else [n]
  | _ => [n]

/-- For each of the names, the first module that declares it. -/
def homesOf (modules : Array Compiled) (names : Std.HashSet Name) : Std.HashMap Name Nat := Id.run do
  let mut out := {}
  for h : i in [0:modules.size] do
    let d := modules[i].shown
    for ns in [d.constNames, d.extraConstNames] do
      for n in ns do
        if names.contains n && !out.contains n then out := out.insert n i
  return out

/-- Whether Lean makes this name from that of a declaration. -/
def reserved (homes : Std.HashMap Name Nat) (n : Name) : Bool :=
  match n with
  | .str p s => isMade s && homes.contains p
  | _ => false

/-- The declaration that a reference is about.  Lean makes names such as `f.eq_1` again wherever they are
needed, so the reference is about `f`. -/
partial def referent (homes : Std.HashMap Name Nat) (n : Name) : Name :=
  match n with
  | .str p s => if s.startsWith "_simp_" || reserved homes n then referent homes p else n
  | _ => n

/-- The name that the expression of a name literal stands for. -/
partial def literalName? (e : Expr) : Option Name :=
  let str? : Expr → Option String | .lit (.strVal s) => some s | _ => none
  let args := e.getAppArgs
  match e.getAppFn with
  | .const ``Name.anonymous _ => some .anonymous
  | .const ``Name.mkSimple _ => (args[0]?.bind str?).map (.str .anonymous ·)
  | .const (.str ``Lean.Name k) _ =>
    if k == "str" || k == "mkStr" then do
      return .str (← literalName? (← args[0]?)) (← str? (← args[1]?))
    else if k.startsWith "mkStr" then do
      return (← args.mapM str?).foldl .str .anonymous
    else none
  | _ => none

/-- The declarations that the quotations in `e` name. -/
def quoted (e : Expr) : Array Name := Id.run do
  let mut out := #[]
  if (e.find? (·.isConstOf ``Syntax.Preresolved.decl)).isNone then return out
  let mut todo := #[e]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .app f a =>
      if e.isAppOfArity ``Syntax.Preresolved.decl 2 then
        if let some n := literalName? e.appFn!.appArg! then out := out.push n
      todo := todo.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | .mdata _ e | .proj _ _ e => todo := todo.push e
    | _ => pure ()
  return out

structure Need where
  module : Nat
  kind : Kind
deriving BEq, Hashable

/-- The declarations that a module marks as `meta`, or compiles for use at compile time. -/
unsafe def metaNames (d : ModuleData) : Std.HashSet Name :=
  (Std.HashSet.ofArray (entriesOf Name d `Lean.metaExt)).insertMany (entriesOf Name d `Lean.declMetaExt)

/-- The words of the syntax that a module declares. -/
def syntaxWords (d : ModuleData) : Array String := Id.run do
  let mut out := #[]
  for ci in d.constants do
    if ci.type.isConstOf ``ParserDescr || ci.type.isConstOf ``TrailingParserDescr then
      if let some v := ci.value? (allowOpaque := true) then
        let mut todo := #[v]
        while !todo.isEmpty do
          let e := todo.back!
          todo := todo.pop
          match e with
          | .app f a =>
            todo := todo.push f |>.push a
            if let (.const c _, some (Expr.lit (.strVal w))) := (f.getAppFn, (f.getAppArgs.push a)[0]?) then
              if c == ``ParserDescr.symbol || c == ``ParserDescr.nonReservedSymbol then
                let w := w.trimAscii.toString
                if w.length > 1 && w.front.isAlpha && !out.contains w then out := out.push w
          | _ => pure ()
  return out

/-- The declarations of other modules that the source of `name` mentions. -/
def mentions (name : Name) (ilean : System.FilePath) : IO (Array Name) := do
  let refs := (← Server.Ilean.load ilean).references
  let mut out := #[]
  for (ident, _) in refs do
    if let .const m n := ident then
      if m != text name then out := out.push n.toName
  return out

/-- A module to examine: its declarations with the constants that they use, by kind. -/
structure Examined where
  index : Nat
  full : ModuleData
  metas : Std.HashSet Name
  uses : Array (Name × Kind × Array Name)
  mentioned : Array Name

/-- The constants that the declarations of a module use. -/
unsafe def examine (index : Nat) (m : Compiled) (ilean : System.FilePath) : IO Examined := do
  let full ← m.full
  let metas := metaNames full
  let isMeta (n : Name) : Bool := !m.shown.isModule ||
    let n := if n.isStr && (n.getString!.startsWith "match_" || n.getString! == "_unsafe_rec") then n.getPrefix else n
    metas.contains (if n.isStr && n.getString! == "_boxed" then n.getPrefix else n)
  let mut shown : Std.HashMap Name ConstantInfo := {}
  for ci in m.shown.constants do shown := shown.insert ci.name ci
  let mut uses := #[]
  for ci in full.constants do
    let pub? := guard (!isPrivateName ci.name) *> shown[ci.name]?
    let comptime := isMeta ci.name
    let typeKind : Kind := { pub := pub?.isSome, comptime }
    uses := uses.push (ci.name, typeKind, ci.type.getUsedConstants)
    if let some v := ci.value? (allowOpaque := true) then
      let k := if comptime then typeKind else { typeKind with pub := pub?.any (·.hasValue (allowOpaque := true)) }
      uses := uses.push (ci.name, k, v.getUsedConstants)
      if comptime then
        uses := uses.push (ci.name, { pub := pub?.isSome, comptime := false }, quoted v)
  return { index, full, metas, uses, mentioned := ← mentions m.name ilean }

unsafe def main (args : List String) : IO Unit := do
  let request : Request ← IO.ofExcept <| (Json.parse (← IO.FS.readFile args.head!)).bind fromJson?
  let (modules, index) ← readAll request
  let out ← IO.getStdout
  let line (fields : List (String × Json)) := out.putStrLn (Json.mkObj fields).compress
  for m in modules do
    line [("module", text m.name), ("imports", .arr <| m.shown.imports.map fun i =>
      .arr #[text i.module, i.isExported, i.isMeta, i.importAll])]
  unless request.near.isEmpty do
    for m in modules do
      for c in m.shown.constNames do
        if let .str _ last := c then
          if request.near.any (last.startsWith ·) && !c.isInternal && !isPrivateName c then
            line [("near", text c), ("from", text m.name)]
  unless request.namespaces.isEmpty do
    let wanted := Std.HashSet.ofArray request.namespaces
    for m in modules do
      let found := (entriesOf Name m.shown `Lean.namespacesExt).filter wanted.contains
      unless found.isEmpty do
        line [("namespacesOf", text m.name), ("found", toJson (found.map text))]
  if request.modules.isEmpty then return
  let mut examined := #[]
  for (n, ilean, _) in request.modules do
    if let some i := index[n]? then examined := examined.push (← examine i modules[i]! ilean)
  let mut names : Std.HashSet Name := {}
  for x in examined do
    for (user, _, used) in x.uses do
      for n in used.push user do
        unless names.contains n do names := names.insertMany (candidates n)
    for n in x.mentioned do names := names.insertMany (candidates n)
  let homes := homesOf modules names
  -- the modules that give an attribute to a declaration of another one
  let mut attributed : Std.HashMap Name (Array Nat) := {}
  let mut givers : Std.HashSet Nat := {}
  for h : i in [0:modules.size] do
    for (e : IndirectModUse) in entriesOf IndirectModUse modules[i].shown `Lean.indirectModUseExt do
      givers := givers.insert i
      attributed := attributed.alter e.declName fun js => some ((js.getD #[]).push i)
  let mut metas : Std.HashMap Nat (Std.HashSet Name) := {}
  let mut words : Std.HashMap Nat (Array String) := {}
  for x in examined do
    let mut needs : Std.HashMap Need (Name × Name) := {}
    let mut used : Std.HashSet Name := {}
    let mut seen : Std.HashSet (Name × Kind) := {}
    for (user, k, ns) in x.uses do
      -- An equation such as `f.eq_1` appears in the module of the proof that first needs it.  It is no reason
      -- for a public import of `f`.
      let k := { k with pub := k.pub && !reserved homes user }
      for n in ns do
        if seen.contains (n, k) then continue
        seen := seen.insert (n, k)
        let c := referent homes n
        used := used.insert c
        let some j := homes[c]? | continue
        if j == x.index then continue
        let mut kind := k
        if k.comptime then
          if !metas.contains j then metas := metas.insert j (metaNames (← modules[j]!.full))
          let c' := (candidates c).getLast!
          if !modules[j]!.shown.isModule || metas[j]!.contains c || metas[j]!.contains c' then kind := { k with comptime := false }
        let need := { module := j, kind }
        if !needs.contains need then needs := needs.insert need (user, c)
    -- The elaborator also notes the modules that give an attribute to a declaration it was asked about, such
    -- as `Aesop.BuiltinRules` for `And`.  (The declaration can be a simp lemma that led to nothing, so no
    -- proof has to name it.)  One of them matters if the file uses its syntax: `scripts/fix_imports.py`
    -- looks for its words in the text.
    let mut doubtful := #[]
    for use in entriesOf ExtraModUse x.full `Lean.extraModUses do
      let some j := index[use.module]? | continue
      let need := { module := j, kind := { pub := use.isExported, comptime := use.isMeta } }
      if j == x.index || needs.contains need then continue
      if givers.contains j && !(`OSR).isPrefixOf use.module then
        unless doubtful.contains need do doubtful := doubtful.push need
      else
        needs := needs.insert need (.anonymous, .anonymous)
    let mentioned := x.mentioned.filterMap fun n => do
      let c := referent homes n
      let j ← homes[c]?
      guard (j != x.index)
      -- what Lean itself defines (options, simprocs, syntax) works without an import
      guard !(`Lean).isPrefixOf modules[j]!.name
      return (modules[j]!.name, c)
    used := used.insertMany (mentioned.map (·.2))
    let indirect := used.fold (init := #[]) fun a c =>
      a ++ ((attributed[c]?.getD #[]).filter (· != x.index)).map fun j => Json.arr #[text modules[j]!.name, text c]
    for n in doubtful do
      unless words.contains n.module do words := words.insert n.module (syntaxWords (← modules[n.module]!.full))
    line [("needsOf", text modules[x.index]!.name), ("declares", x.full.constants.size),
      ("needs", .arr <| needs.toArray.map fun (n, (user, c)) =>
        .arr #[text modules[n.module]!.name, n.kind.text, text (privateToUserName user), text (privateToUserName c)]),
      ("doubtful", .arr <| doubtful.map fun n =>
        .arr #[text modules[n.module]!.name, n.kind.text, toJson words[n.module]!]),
      ("mentions", .arr <| mentioned.map fun (m, c) => .arr #[text m, text c]), ("indirect", .arr indirect)]
