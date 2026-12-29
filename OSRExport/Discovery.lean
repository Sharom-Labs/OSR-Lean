import OSR.Export
import OSR.FractionalPower.PrincipalValues.Statement
import OSR.HeadSemantics
import OSR.Toolkit.NoCommonDomain
import OSR.Toolkit.OffCutThin
import OSR.Registry
import OSRExport.SettledHeads
import OSRText.Table

/-!
# Name-based proof discovery (core v2)

The exporter (`OSRExport/Request.lean`) no longer reads hand-written catalogue lists. It reads
`data/layout-v2.tsv`, one row per rule (variants included), and finds each rule's proofs
**by name** (docs/core-v2.md, "Names").  For a row with rule declaration `<decl>`:

| Name | Required type |
|---|---|
| `<decl>_holds_real` / `_complex` | `OSR.Calculus.CalculusRule.HoldsForAllExponents <decl> <domain>`, or `HoldsForAllExponentsWithHeads <decl>.heads <decl> <domain>` |
| `<decl>_holds_real_integer_exponents` / `_complex_` | `OSR.Calculus.CalculusRule.Holds <decl> <domain>`, or `HoldsForIntegerExponentsWithHeads <decl>.heads <decl> <domain>` |
| `<decl>_holds_<d>_with_heads[_integer_exponents]` | the statement with `<decl>.heads`, when the name without `_with_heads` has the statement without them |
| `<decl>_branch_cuts_thin_real` | `OSR.Calculus.CalculusRule.OffCutThinReal <decl>.heads <decl>`: what the rule leaves out over ℝ contains no interval |
| `<decl>_not_holds_<d>…` | the negation (`Not …`) |

The candidates of a proof are the sixteen names of the other rows together with the row's `theorems` column (every name
listed there must be one of them).  For each candidate that exists:

1. it is a theorem whose type is *exactly* one of the expressions above (a correctly named theorem with
   any other type is an error);
2. it is declared in the row's `proofs_module`, or in another `Proofs<k>` module of the same
   section that this module imports, so that a later proof of a rule can go to a new module
   (anywhere else is an error); the rule itself is declared in the row's stated module or in one
   of these;
3. it depends only on `propext`, `Classical.choice` and `Quot.sound`;
4. a counterexample has a non-empty docstring, which is its finding;
5. a rule that is not v1 (`CalculusRule.isV1 = false`) has no `Holds`/`HoldsForAllExponents` theorem or
   counterexample: those statements are vacuous (or meaningless) under the v1 interpretation;
6. the head list `<decl>.heads` names exactly the rule's head symbols, by declarations of `OSR/Heads`, and a
   rule proved with fractional powers has only integer exponents inside binders, in its conditions and its integrand;
7. a rule has no theorem in a domain where it has no instance (`data/no-instance.tsv`);
8. a rule is listed in `data/no-common-domain.tsv` exactly if `<decl>_no_common_real_domain` exists,
   with the type `OSR.Calculus.CalculusRule.NoCommonRealDomain <heads> <decl>` (`<heads>` is `<decl>.heads`, or
   `[]` for a v1 rule).  No point has a real value of its integrand and of its other side, so the
   rule is not applicable over ℝ: a proof there is an error, and a counterexample there is not
   exported.

`<decl>_branch_cuts_thin_real` is not a proof of the rule and goes with one: checks 1 to 3 hold for it too, and
the rule needs a `HoldsForAllExponentsWithHeads` proof over ℝ and branch cuts there.

A candidate that does not exist is unproved.  The rule declaration must evaluate to a `CalculusRule`
whose `id` is the row's `id`.

This module is a library module (`OSRExport`, not part of `OSR`) so that the must-fail tests
(`OSRTest/Discovery.lean`) run the same code as the exporter.
-/

open Lean Meta OSR OSR.Export

namespace OSRExport.Discovery

/-- Axioms accepted in certified proofs (the standard Mathlib foundations). -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-! ## The layout file -/

/-- The columns of `data/layout-v2.tsv`, in order. -/
def layoutColumns : List String :=
  ["id", "section", "stated_module", "proofs_module", "rule_declaration", "theorems"]

/-- One row of `data/layout-v2.tsv`. -/
structure LayoutRow where
  id : String
  /-- The Rubi section, dotted (`1.1.1.2`). -/
  sec : String
  statedModule : Name
  proofsModule : Name
  ruleDecl : Name
  theorems : List Name
  /-- The rule's notes (`data/rule-notes.tsv`), not a column of the layout. -/
  notes : List String := []
  /-- The domains where the rule has no instance (`data/no-instance.tsv`), not a column of the
  layout. -/
  noInstance : List Domain := []
  /-- The domains where the integrand and the other side never both have a value
  (`data/no-common-domain.tsv`), not a column of the layout. -/
  noCommonDomain : List Domain := []
  deriving Inhabited, Repr, BEq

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

/-- The layout's rows with their notes; notes of a rule the layout does not have are an error. -/
def attachNotes (rows : Array LayoutRow) (notes : Std.HashMap String (List String)) :
    Except String (Array LayoutRow) := do
  let ids := rows.foldl (fun (s : Std.HashSet String) r => s.insert r.id) {}
  for (id, _) in notes do
    unless ids.contains id do throw s!"notes: rule {id} is not in the layout"
  return rows.map fun r => { r with notes := notes.getD r.id [] }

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

/-- The layout's rows with the domains where they have no instance; a rule the layout does not have
is an error. -/
def attachNoInstance (rows : Array LayoutRow) (none : Std.HashMap String (List Domain)) :
    Except String (Array LayoutRow) := do
  let ids := rows.foldl (fun (s : Std.HashSet String) r => s.insert r.id) {}
  for (id, _) in none do
    unless ids.contains id do throw s!"no-instance: rule {id} is not in the layout"
  return rows.map fun r => { r with noInstance := none.getD r.id [] }

/-- The layout's rows with the domains where their two sides never both have a value (see
`attachNoInstance`).  The criterion is stated over ℝ only. -/
def attachNoCommonDomain (rows : Array LayoutRow) (none : Std.HashMap String (List Domain)) :
    Except String (Array LayoutRow) := do
  let ids := rows.foldl (fun (s : Std.HashSet String) r => s.insert r.id) {}
  for (id, doms) in none do
    unless ids.contains id do throw s!"no-common-domain: rule {id} is not in the layout"
    unless doms == [.real] do throw s!"no-common-domain: {id} is listed for another domain than real"
  return rows.map fun r => { r with noCommonDomain := none.getD r.id [] }

/-! ## Candidate names -/

/-- The statement families. -/
inductive StatementKind where
  /-- `CalculusRule.Holds` (v1). -/
  | holds
  /-- `CalculusRule.HoldsForAllExponents` (`fractional_powers/1`). -/
  | holdsF
  /-- `CalculusRule.HoldsForIntegerExponentsWithHeads` (core v2, open heads). -/
  | holdsX
  /-- `CalculusRule.HoldsForAllExponentsWithHeads` (core v2 in `fractional_powers/1`). -/
  | holdsFX
  deriving DecidableEq, BEq, Repr, Inhabited

def StatementKind.statementConst : StatementKind → Name
  | .holds => ``Calculus.CalculusRule.Holds
  | .holdsF => ``Calculus.CalculusRule.HoldsForAllExponents
  | .holdsX => ``Calculus.CalculusRule.HoldsForIntegerExponentsWithHeads
  | .holdsFX => ``Calculus.CalculusRule.HoldsForAllExponentsWithHeads

/-- Whether the statement uses the open heads (`<decl>.heads`). -/
def StatementKind.usesHeads : StatementKind → Bool
  | .holdsX | .holdsFX => true
  | _ => false

/-- Whether the statement is in `fractional_powers/1`. -/
def StatementKind.isFractional : StatementKind → Bool
  | .holdsF | .holdsFX => true
  | _ => false

/-- The kind with these two properties. -/
def StatementKind.of (fractional usesHeads : Bool) : StatementKind :=
  match fractional, usesHeads with
  | false, false => .holds
  | true, false => .holdsF
  | false, true => .holdsX
  | true, true => .holdsFX

/-- What a candidate name claims. -/
structure Claim where
  kind : StatementKind
  refuted : Bool
  domain : Domain
  deriving BEq, Repr, Inhabited

def domainKey : Domain → String
  | .real => "real"
  | .complex => "complex"
  | .boolean => "boolean"

def domainConstantName : Domain → Name
  | .real => ``OSR.Domain.real
  | .complex => ``OSR.Domain.complex
  | .boolean => ``OSR.Domain.boolean

/-- What a proof's name says.  It does not say whether the statement uses the rule's heads, unless a rule has
both statements: `withHeads` marks the one that does. -/
structure Candidate where
  refuted : Bool
  domain : Domain
  fractional : Bool
  withHeads : Bool
  deriving BEq, Repr, Inhabited

/-- `<decl>_[not_]holds_<domain>[_with_heads][_integer_exponents]`. -/
def candidateName (decl : Name) (c : Candidate) : Name :=
  .str decl.getPrefix <| decl.getString! ++ (if c.refuted then "_not_holds_" else "_holds_") ++
    domainKey c.domain ++ (if c.withHeads then "_with_heads" else "") ++
    (if c.fractional then "" else "_integer_exponents")

/-- Every candidate name of `decl`, proofs before counterexamples, and a name `…_with_heads…` after the one
without it. -/
def claimsWithCandidateNames (decl : Name) : List (Candidate × Name) :=
  [false, true].flatMap fun refuted => [false, true].flatMap fun withHeads =>
    [false, true].flatMap fun fractional => [Domain.real, .complex].map fun domain =>
      let c : Candidate := { refuted, domain, fractional, withHeads }
      (c, candidateName decl c)

/-- What a theorem of this type claims under a candidate name.  A type that states nothing about a rule gets the
claim that the rule should have, so that `checkFound` refuses it and shows what it expected. -/
def Candidate.claim (c : Candidate) (type : Lean.Expr) (isV1 : Bool) : Claim :=
  let stated := if type.isAppOfArity ``Not 1 then type.appArg! else type
  let plain := StatementKind.of c.fractional false
  let opened := StatementKind.of c.fractional true
  let kind :=
    if c.withHeads || stated.isAppOf opened.statementConst then opened
    else if stated.isAppOf plain.statementConst || isV1 then plain
    else opened
  { kind, refuted := c.refuted, domain := c.domain }

/-- The theorem type a claim requires. -/
def expectedType (decl : Name) (c : Claim) : Lean.Expr :=
  let dom := mkConst (domainConstantName c.domain)
  let stmt :=
    if c.kind.usesHeads then
      mkApp3 (mkConst c.kind.statementConst) (mkConst (decl ++ `heads)) (mkConst decl) dom
    else mkApp2 (mkConst c.kind.statementConst) (mkConst decl) dom
  if c.refuted then mkApp (mkConst ``Not) stmt else stmt

/-- The statement as text, for the export. -/
def statementText (decl : Name) (c : Claim) : String :=
  let heads := if c.kind.usesHeads then s!"{decl ++ `heads} " else ""
  let s := s!"{c.kind.statementConst} {heads}{decl} {domainConstantName c.domain}"
  if c.refuted then "¬ " ++ s else s

/-! ## Discovery -/

/-- A theorem found for a rule. -/
structure FoundTheorem where
  claim : Claim
  thm : Name
  axioms : List Name
  /-- The docstring of a counterexample: its finding. -/
  finding : Option String := none
  deriving Inhabited, Repr

/-- What discovery found for one row. -/
structure DiscoveredRule where
  row : LayoutRow
  rule : Calculus.CalculusRule
  found : Array FoundTheorem
  /-- The domains where one of the rule's heads has no meaning. -/
  headless : List Domain := []
  /-- Whether `<decl>_branch_cuts_thin_real` exists. -/
  offCutThin : Bool := false
  deriving Inhabited

/-- The mapping assurance of a rule, `syms` being its symbols that count.  Head symbols have their
meaning in `OSR/Heads/`, not in the registry: `unsupported` where a head has none, `provisional` where
its meaning is not settled (`OSRExport/SettledHeads.lean`), else the weakest assurance of its symbols. -/
def DiscoveredRule.assurance (d : DiscoveredRule) (syms : List OpenMathSymbol) (dom : Domain) : Assurance :=
  let heads := d.rule.headSymbols
  let reg := Registry.mappingAssurance (syms.filter (!heads.contains ·)) dom
  let settled := heads.map (settled? · dom)
  if heads.isEmpty then reg
  else if d.headless.contains dom || reg == .unsupported then .unsupported
  else if reg == .provisional || settled.any (·.isNone) then .provisional
  else if reg == .reviewed || settled.any (·.any (·.assurance == .reviewed)) then .reviewed
  else .formallyRelated

def DiscoveredRule.find? (d : DiscoveredRule) (kind : StatementKind) (refuted : Bool) (dom : Domain) :
    Option FoundTheorem :=
  d.found.find? fun f => f.claim == { kind, refuted, domain := dom }

/-- The value of a `CalculusRule` declaration (its type is checked first: `evalConst` trusts it). -/
unsafe def evalCRule (decl : Name) : MetaM Calculus.CalculusRule := do
  let some info := (← getEnv).find? decl | throwError "{decl} does not exist"
  unless info.type == mkConst ``Calculus.CalculusRule do
    throwError "{decl} is not a CalculusRule: it has type{indentExpr info.type}"
  evalConst Calculus.CalculusRule decl

/-- The module a constant was declared in (`none`: the current file). -/
def declaringModule? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- Whether the proofs of a row with the proofs module `main` may be in `m`: `m` is `main`, or a
`Proofs<k>` module of the same section that `main` imports, directly or through other such
modules. -/
def isProofsModule (env : Environment) (main m : Name) : Bool := Id.run do
  let inSection (n : Name) : Bool :=
    match n with
    | .str p last => p == main.getPrefix && last.startsWith "Proofs"
    | _ => false
  if m == main then return true
  unless inSection m do return false
  let mut seen : NameSet := {}
  let mut todo := [main]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if n == m then return true
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdx? n | continue
    let some d := env.header.moduleData[i.toNat]? | continue
    for x in d.imports do
      if inSection x.module then todo := x.module :: todo
  return false

/-- `s` without leading and trailing whitespace. -/
def trimWhitespace (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- An existing theorem of the row, in its proofs module. -/
def checkPlace (row : LayoutRow) (thm : Name) : MetaM Unit := do
  let env ← getEnv
  let some info := env.find? thm | throwError "{row.id}: {thm} does not exist"
  unless info matches .thmInfo _ do
    throwError "{row.id}: {thm} is not a theorem"
  match declaringModule? env thm with
  | some m =>
    unless isProofsModule env row.proofsModule m do
      throwError "{row.id}: {thm} is declared in {m}; the proofs of this rule must be in {row.proofsModule}"
  | none =>
    throwError "{row.id}: {thm} is not declared in an imported module; it must be in {row.proofsModule}"

/-- The checks of an existing candidate that need no type comparison and no axiom traversal:
it is a theorem, not a v1
statement of a rule that is not v1, in the row's proofs module, and a counterexample has a
docstring.  Returns the found theorem with no axioms yet. -/
def locateCandidate (row : LayoutRow) (isV1 : Bool) (c : Claim) (thm : Name) : MetaM FoundTheorem := do
  let env ← getEnv
  checkPlace row thm
  if !isV1 && (c.kind == .holds || c.kind == .holdsF) then
    throwError "{row.id}: {thm} states {c.kind.statementConst} of a rule that is not v1 \
      (CalculusRule.isV1 = false); state it with {(StatementKind.of c.kind.isFractional true).statementConst}"
  let mut finding := none
  if c.refuted then
    let doc := trimWhitespace ((← findDocString? env thm).getD "")
    if doc.isEmpty then
      throwError "{row.id}: counterexample {thm} has no docstring; its docstring is the finding \
        and must say what fails"
    finding := some doc
  return { claim := c, thm, axioms := [], finding }

/-- The theorem `thm` has exactly the type `expected` and uses the standard axioms only.  Returns its
axioms. -/
def checkTheorem (row : LayoutRow) (thm : Name) (expected : Lean.Expr) : MetaM (List Name) := do
  let some info := (← getEnv).find? thm | throwError "{row.id}: {thm} does not exist"
  unless info.type == expected do
    throwError "{row.id}: {thm} has type{indentExpr info.type}\nexpected exactly{indentExpr expected}"
  let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
  let forbidden := axioms.filter (· ∉ standardAxioms)
  unless forbidden.isEmpty do
    throwError "{row.id}: {thm} depends on forbidden axioms {forbidden}"
  return axioms

/-- The remaining checks of a located theorem: its type is exactly the claim's statement and it
uses the standard axioms only.  Returns it with its axioms. -/
def checkFound (row : LayoutRow) (f : FoundTheorem) : MetaM FoundTheorem :=
  return { f with axioms := ← checkTheorem row f.thm (expectedType row.ruleDecl f.claim) }

/-- The name of the theorem that a rule leaves out no interval over ℝ. -/
def offCutThinName (decl : Name) : Name := .str decl.getPrefix s!"{decl.getString!}_branch_cuts_thin_real"

/-- Its type. -/
def offCutThinType (decl : Name) : Lean.Expr :=
  mkApp2 (mkConst ``Calculus.CalculusRule.OffCutThinReal) (mkConst (decl ++ `heads)) (mkConst decl)

/-- The name of the theorem that no point has a real value of both sides of a rule. -/
def noCommonDomainName (decl : Name) : Name :=
  .str decl.getPrefix s!"{decl.getString!}_no_common_real_domain"

/-- Its type.  A v1 rule has no list of heads. -/
def noCommonDomainType (decl : Name) (isV1 : Bool) : Lean.Expr :=
  let heads := if isV1 then mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``HeadSemantics)
    else mkConst (decl ++ `heads)
  mkApp2 (mkConst ``Calculus.CalculusRule.NoCommonRealDomain) heads (mkConst decl)

/-! ### Powers inside a binder

The functions of `x` that a binder is applied to are read with integer powers under every semantics,
`fractional_powers/1` too (`OSR.FractionalPower.evalWithPowers` passes `evalBodies`).  The functions of a predicate
are read with the powers of the semantics (`OSR.FractionalPower.ConditionHoldsWithPowers` passes `evalBodiesAsFunctionsWithPowers`), except inside a
binder.  A power inside a binder whose exponent need not be an integer would have no value, and a proof
with fractional powers would not say what it seems to.  In a result, an exponent can be an integer for a
reason that the statement does not show, such as the index of a sum, so only conditions and integrands
are checked. -/

/-- The terms that the conditions say are integers. -/
def integerTerms (cs : List Condition) : List OSR.Expr :=
  cs.filterMap fun | .int a => some a | _ => none

/-- `e` is an integer by its form, if the terms `known` are. -/
def isIntegerTerm (known : List OSR.Expr) (e : OSR.Expr) : Bool :=
  known.contains e || match e with
    | .int _ => true
    | .app1 .neg a => isIntegerTerm known a
    | .app2 .add a b | .app2 .sub a b | .app2 .mul a b => isIntegerTerm known a && isIntegerTerm known b
    | .pow a (.int n) => 0 ≤ n && isIntegerTerm known a
    | _ => false

/-- The exponents in `e` that need not be integers: all of them if `inside`, and otherwise only those in
functions that a binder is applied to. -/
def possiblyNonintegerExponents (known : List OSR.Expr) (inside : Bool) : OSR.Expr → List OSR.Expr
  | .pow a p => (if inside && !isIntegerTerm known p then [p] else []) ++
      possiblyNonintegerExponents known inside a ++ possiblyNonintegerExponents known inside p
  | .app1 _ a | .head _ a | .fn _ a => possiblyNonintegerExponents known inside a
  | .app2 _ a b | .cons a b => possiblyNonintegerExponents known inside a ++ possiblyNonintegerExponents known inside b
  | .bind _ _ b a => possiblyNonintegerExponents known true b ++ possiblyNonintegerExponents known inside a
  | .var _ | .int _ | .const _ | .nil => []

def possiblyNonintegerExponentsOfCondition (known : List OSR.Expr) : Condition → List OSR.Expr
  | .ne a b | .gt a b | .eq a b | .ge a b => possiblyNonintegerExponents known false a ++ possiblyNonintegerExponents known false b
  | .int a | .nint a | .rat a | .nrat a | .defined a => possiblyNonintegerExponents known false a
  | .or c d => possiblyNonintegerExponentsOfCondition known c ++ possiblyNonintegerExponentsOfCondition known d
  | .pred _ _ b a => possiblyNonintegerExponents known false b ++ possiblyNonintegerExponents known false a

/-- The exponents inside binders, in the conditions and the integrand of a rule, that need not be integers. -/
def possiblyNonintegerExponentsInHeads (rule : Calculus.CalculusRule) : List OSR.Expr :=
  let known := integerTerms rule.conditions
  possiblyNonintegerExponents known false rule.body ++ rule.conditions.flatMap (possiblyNonintegerExponentsOfCondition known)

/-- The domains where one of the rule's heads (`<decl>.heads`) has no meaning.  The list must name
exactly the rule's head symbols, and each of its entries is a declaration of `OSR/Heads`, so that a symbol
has the one meaning that the symbol table gives. -/
def domainsWhereSomeHeadHasNoMeaning (row : LayoutRow) (rule : Calculus.CalculusRule) : MetaM (List Domain) := do
  let syms := rule.headSymbols
  if syms.isEmpty then return []
  let decl := row.ruleDecl ++ `heads
  unless (← getEnv).contains decl do throwError "{row.id}: {decl} does not exist"
  let mut heads := #[]
  let mut l ← whnf (mkConst decl)
  while l.isAppOfArity ``List.cons 3 do
    heads := heads.push (l.getArg! 1)
    l ← whnf (l.getArg! 2)
  unless l.isAppOf ``List.nil && heads.size == syms.length do
    throwError "{row.id}: {decl} does not list the {syms.length} head symbols of the rule"
  for h in heads do
    unless h.isConst && ((declaringModule? (← getEnv) h.constName!).any (`OSR.Heads).isPrefixOf) do
      throwError "{row.id}: {decl} lists {h}, which is not a declaration of OSR/Heads"
  for s in syms do
    let e := mkApp2 (mkConst ``OpenMathSymbol.mk) (mkStrLit s.cd) (mkStrLit s.name)
    unless ← heads.anyM fun h => isDefEq (mkApp (mkConst ``HeadSemantics.sym) h) e do
      throwError "{row.id}: {decl} does not list {s.uri}"
  let mut out := []
  for (dom, field) in [(Domain.complex, ``HeadSemantics.complex), (.real, ``HeadSemantics.real)] do
    for h in heads do
      let m ← whnf (mkApp (mkConst field) h)
      if m.isAppOf ``Option.none then out := dom :: out.erase dom
      else unless m.isAppOf ``Option.some do
        throwError "{row.id}: cannot tell whether {h} has a meaning over {dom.key}"
  return out

/-- The cheap part of discovery (see `locateCandidate`): the rule's value and identifier, the
layout's names, and the located theorems (without axioms). -/
unsafe def locateRow (row : LayoutRow) : MetaM DiscoveredRule := do
  let env ← getEnv
  unless env.contains row.ruleDecl do
    throwError "{row.id}: rule declaration {row.ruleDecl} does not exist"
  if let some m := declaringModule? env row.ruleDecl then
    unless m == row.statedModule || isProofsModule env row.proofsModule m do
      throwError "{row.id}: {row.ruleDecl} is declared in {m}, not in {row.statedModule} or \
        {row.proofsModule}"
  let rule ← evalCRule row.ruleDecl
  unless rule.id == row.id do
    throwError "{row.id}: {row.ruleDecl} has the identifier {rule.id}"
  let names := claimsWithCandidateNames row.ruleDecl
  for t in row.theorems do
    unless names.any (·.2 == t) do
      throwError "{row.id}: layout names {t}, which is not a proof name of {row.ruleDecl}"
  let isV1 := rule.isV1
  let mut found := #[]
  for (c, thm) in names do
    if let some info := env.find? thm then
      let claim := c.claim info.type isV1
      if c.withHeads && !found.any (·.claim == { claim with kind := StatementKind.of c.fractional false }) then
        throwError "{row.id}: {thm} must be named {candidateName row.ruleDecl { c with withHeads := false }}: \
          `_with_heads` is only for a rule that has the statement without heads too"
      found := found.push (← locateCandidate row isV1 claim thm)
  if found.any fun f => f.claim.kind == .holdsF || f.claim.kind == .holdsFX then
    if let p :: _ := possiblyNonintegerExponentsInHeads rule then
      throwError "{row.id}: a binder is applied to a function with the exponent {repr p}, which the conditions \
        do not declare to be an integer; inside a binder, powers have integer exponents only"
  -- A statement and its negation cannot both be proved with the standard axioms; refuse it
  -- anyway rather than export a contradiction.
  for f in found do
    if f.claim.refuted then
      if let some p := found.find? (·.claim == { f.claim with refuted := false }) then
        throwError "{row.id}: both {p.thm} and its negation {f.thm}"
    if row.noInstance.contains f.claim.domain then
      throwError "{row.id}: {f.thm} is vacuous: the rule has no instance over that domain (data/no-instance.tsv)"
    if row.noCommonDomain.contains f.claim.domain && !f.claim.refuted then
      throwError "{row.id}: {f.thm} is proved where the two sides never both have a value \
        (data/no-common-domain.tsv)"
  let common := noCommonDomainName row.ruleDecl
  if env.contains common then
    checkPlace row common
    if row.noCommonDomain.isEmpty then
      throwError "{row.id}: {common} exists, but data/no-common-domain.tsv does not list the rule"
  else unless row.noCommonDomain.isEmpty do
    throwError "{row.id}: data/no-common-domain.tsv lists the rule, but {common} does not exist"
  let thin := offCutThinName row.ruleDecl
  let offCutThin := env.contains thin
  if offCutThin then
    checkPlace row thin
    unless !rule.offCutReal.isEmpty && found.any (·.claim == ⟨.holdsFX, false, .real⟩) do
      throwError "{row.id}: {thin} needs a HoldsForAllExponentsWithHeads proof over ℝ and branch cuts there"
  -- Not applicable, not refuted.
  found := found.filter fun f => !row.noCommonDomain.contains f.claim.domain
  return { row, rule, found, headless := ← domainsWhereSomeHeadHasNoMeaning row rule, offCutThin }

/-- Discover and audit the proofs of one row (see the module docstring). -/
unsafe def discoverRow (row : LayoutRow) : MetaM DiscoveredRule := do
  let d ← locateRow row
  if d.offCutThin then
    let _ ← checkTheorem row (offCutThinName row.ruleDecl) (offCutThinType row.ruleDecl)
  unless row.noCommonDomain.isEmpty do
    let _ ← checkTheorem row (noCommonDomainName row.ruleDecl)
      (noCommonDomainType row.ruleDecl d.rule.isV1)
  return { d with found := ← d.found.mapM (checkFound row) }

end OSRExport.Discovery
