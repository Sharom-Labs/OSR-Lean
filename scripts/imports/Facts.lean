import Lean

/-! What compiled modules need from other modules (`scripts/fix_imports.py` decides what to import).

    lean --run Facts.lean REQUEST.json

The request has `modules`: the name of each module to examine, its `.ilean` file, and, if it is not on
LEAN_PATH, its other compiled files; `load`: more modules to load; `namespaces`: names whose modules are
wanted; and `near`: beginnings of names.  The answer goes to standard output, one JSON object per line:
`module` (a loaded module with its imports), `namespacesOf`, one `needsOf` per module to examine, and
`near` (the declarations whose last part begins like that, and their modules).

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

/-- As in shake: matchers are not marked `meta` themselves. -/
def isDeclMeta' (env : Environment) (n : Name) : Bool :=
  let n := if n.isStr && (n.getString!.startsWith "match_" || n.getString! == "_unsafe_rec") then n.getPrefix else n
  isMarkedMeta env n || isDeclMeta env n

/-- The declaration that a reference is about.  Lean makes names such as `f.eq_1` again wherever they are
needed, so the reference is about `f`. -/
partial def referent (env : Environment) (n : Name) : Name :=
  if n.isStr && n.getString!.startsWith "_simp_" then referent env n.getPrefix
  else if !n.isAtomic && isReservedName env n then referent env n.getPrefix
  else n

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
  module : ModuleIdx
  kind : Kind
deriving BEq, Hashable

/-- What module `i` needs, each with an example: the user and the used declaration. -/
def needsOf (env : Environment) (i : ModuleIdx) (constants : Array ConstantInfo) (attributed : Std.HashMap Name (Array ModuleIdx)) :
    Std.HashMap Need (Name × Name) × Std.HashSet Name × Array Need := Id.run do
  let mut out : Std.HashMap Need (Name × Name) := {}
  let mut used : Std.HashSet Name := {}
  let exporting := env.setExporting true
  let mut seen : Std.HashSet (Name × Kind) := {}
  for ci in constants do
    -- An equation such as `f.eq_1` appears in the module of the proof that first needs it.  It is no reason
    -- for a public import of `f`.
    let pub? := guard (!isPrivateName ci.name && !isReservedName env ci.name) *> exporting.find? ci.name
    let comptime := isDeclMeta' env ci.name
    let typeKind : Kind := { pub := pub?.isSome, comptime }
    let mut parts := #[(typeKind, ci.type.getUsedConstants)]
    if let some v := ci.value? (allowOpaque := true) then
      let k := if comptime then typeKind else
        { typeKind with pub := pub?.any (·.hasValue (allowOpaque := true)) }
      parts := parts.push (k, v.getUsedConstants)
      if comptime then
        parts := parts.push ({ pub := pub?.isSome, comptime := false }, quoted v)
    for (k, names) in parts do
      for n in names do
        if seen.contains (n, k) then continue
        seen := seen.insert (n, k)
        let c := referent env n
        used := used.insert c
        if let some j := env.getModuleIdxFor? c then
          let need := { module := j, kind := { k with comptime := k.comptime && !isDeclMeta' env c } }
          if j != i && !out.contains need then out := out.insert need (ci.name, c)
  -- The elaborator also notes the modules that give an attribute to a declaration it was asked about, such
  -- as `Aesop.BuiltinRules` for `And`.  One of them matters if the file uses its syntax: `scripts/fix_imports.py`
  -- looks for its words in the text.
  let mut doubtful := #[]
  -- (The declaration can be a simp lemma that led to nothing, so no proof has to name it.)
  let bystanders := attributed.fold (init := ({} : Std.HashSet ModuleIdx)) fun s _ js => s.insertMany js
  for use in getExtraModUses env i do
    if let some j := env.getModuleIdx? use.module then
      let need := { module := j, kind := { pub := use.isExported, comptime := use.isMeta } }
      if bystanders.contains j && !(`OSR).isPrefixOf use.module then
        if !out.contains need && !doubtful.contains need then doubtful := doubtful.push need
        continue
      if j != i && !out.contains need then out := out.insert need (.anonymous, .anonymous)
  return (out, used, doubtful)

/-- The words of the syntax that module `i` declares. -/
def syntaxWords (env : Environment) (i : ModuleIdx) : Array String := Id.run do
  let mut out := #[]
  for ci in env.header.moduleData[i]!.constants do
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

unsafe def main (args : List String) : IO Unit := do
  let request ← IO.ofExcept <| (Json.parse (← IO.FS.readFile args.head!)).bind fromJson?
  let request : Request := request
  initSearchPath ((← IO.appDir).parent.getD ".")
  let arts := request.modules.foldl (init := ({} : NameMap ImportArtifacts)) fun m (n, _, files) =>
    if files.isEmpty then m else m.insert n (.ofArrays files)
  let imports := (request.load ++ request.modules.map (·.1)).map fun n => ({ module := n } : Import)
  let (_, s) ← (importModulesCore imports (arts := arts) (isExported := true)).run
  let mut env ← finalizeImport s.markAllExported (isModule := true) imports {} (leakEnv := true) (loadExts := false)
  let uses := indirectModUseExt.toEnvExtension.getState env
  let state ← indirectModUseExt.addImportedFn uses.importedEntries { env, opts := {} }
  env := indirectModUseExt.toEnvExtension.setState (asyncMode := .sync) env { uses with state }
  let attributed := indirectModUseExt.getState env
  let names := env.header.moduleNames
  let out ← IO.getStdout
  let line (fields : List (String × Json)) := out.putStrLn (Json.mkObj fields).compress
  for data in env.header.moduleData, name in names do
    line [("module", text name), ("imports", .arr <| data.imports.map fun i =>
      .arr #[text i.module, i.isExported, i.isMeta, i.importAll])]
  unless request.near.isEmpty do
    for data in env.header.moduleData, name in names do
      for c in data.constNames do
        if let .str _ last := c then
          if request.near.any (last.startsWith ·) && !c.isInternal && !isPrivateName c then
            line [("near", text c), ("from", text name)]
  unless request.namespaces.isEmpty do
    let wanted := Std.HashSet.ofArray request.namespaces
    for i in [0:names.size] do
      let entries := (env.header.moduleData[i]!.entries.find? (privateToUserName ·.1 == `Lean.namespacesExt)).map (·.2)
      let found := (unsafeCast (entries.getD #[]) : Array Name).filter wanted.contains
      unless found.isEmpty do
        line [("namespacesOf", text names[i]!), ("found", toJson (found.map text))]
  for (name, ilean, _) in request.modules do
    let some i := env.getModuleIdx? name | continue
    let constants := env.header.moduleData[i]!.constants
    let (needs, used, doubtful) := needsOf env i constants attributed
    let mentioned := (← mentions name ilean).filterMap fun n => do
      let c := referent env n
      let j ← env.getModuleIdxFor? c
      guard (j != i)
      -- what Lean itself defines (options, simprocs, syntax) works without an import
      guard !(`Lean).isPrefixOf names[j]!
      return (names[j]!, c)
    let used := used.insertMany (mentioned.map (·.2))
    -- a module that gives an attribute to another module's declaration
    let indirect := used.fold (init := #[]) fun a c =>
      match attributed[c]? with
      | some js => a ++ js.filterMap fun j => if j == i then none else some <| Json.arr #[text names[j]!, text c]
      | none => a
    line [("needsOf", text name), ("declares", constants.size), ("needs", .arr <| needs.toArray.map fun (n, (user, c)) =>
      .arr #[text names[n.module]!, n.kind.text, text (privateToUserName user), text (privateToUserName c)]),
      ("doubtful", .arr <| doubtful.map fun n =>
        .arr #[text names[n.module]!, n.kind.text, toJson (syntaxWords env n.module)]),
      ("mentions", .arr <| mentioned.map fun (m, c) => .arr #[text m, text c]), ("indirect", .arr indirect)]
