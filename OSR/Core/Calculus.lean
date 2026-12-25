module

public import OSR.Core.Rewrite

@[expose] public section

/-!
# Calculus rules: the data type, its syntactic checks, and the catalogue entry

The statements are in `OSR.Calculus`, the OpenMath objects in `OSR.Core.CalculusObject`, and the
reference rewriter in `OSR.Core.CalculusRewrite`.
-/

namespace OSR.Calculus

open OSR

/-- The shapes of a calculus rule. -/
inductive Shape where
  | deriv
  | limit
  | antideriv
  /-- An antiderivative whose result contains residual integrals. -/
  | antiderivRec
  /-- An antiderivative whose result contains residual integrals, some of them
  evaluated at an expression of the bound variable (v0.1 `Subst`). -/
  | antiderivSubst
  /-- An antiderivative whose residual integrals may use the holes of earlier
  ones (core v2: RUBI's `With`/`Module` locals bound to a residual integral and
  used again).  The integrals are listed in order; integrand `i` may mention
  the holes of integrals `0 … i-1`. -/
  | antiderivShared
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A calculus rule. -/
structure CRule where
  id : String
  legacyId : Option String := none
  shape : Shape
  /-- The bound variable of the lambda. -/
  x : String
  /-- Body of the lambda in the pattern. -/
  body : Expr
  /-- Limit point (limits only). -/
  point : Expr := .int 0
  /-- Body of the resulting lambda (derivatives) or the limit value. -/
  result : Expr
  priority : Nat
  description : String
  provenance : Provenance
  /-- Metavariables whose match must not mention the bound variable (v0.1
  `FreeQ`, an `independent` matching constraint). -/
  independent : List String := []
  /-- Conditions on the metavariables (antiderivative rules only).  The
  reference rewriter does not apply a conditional rule. -/
  conditions : List Cond := []
  /-- Residual integrals (`antiderivRec` only): a hole variable of the result
  and the integrand `H`; the hole stands for `int(λx. H)(x)`. -/
  integrals : List (String × Expr) := []
  /-- Substitutions (`antiderivSubst` only): a hole `h` listed with `g` stands
  for `int(λx. H)(g)`, an antiderivative of `H` evaluated at `g` (v0.1
  `Subst[Int[H, x], x, g]`); a hole not listed stands for `int(λx. H)(x)`. -/
  substs : List (String × Expr) := []
  /-- Excluded points (antiderivative rules only): the rule claims nothing where one of these
  expressions in the bound variable is `0`.  Read by the core v2 statements only
  (`CRule.HoldsX`, `CRule.HoldsFX`), which also demand that the excluded points are isolated. -/
  excluded : List Expr := []
  /-- Branch cuts over ℝ (antiderivative rules only): the rule claims nothing near points where one
  of these expressions in the bound variable is not positive, or undefined.  Read by
  `CRule.HoldsFX` only, which also demands that enough is left (`CutCovers`). -/
  offCutReal : List Expr := []
  /-- Branch cuts over ℂ: the same for points where one of these expressions is `0`, a negative real
  number, or undefined (`CutThin`). -/
  offCutComplex : List Expr := []
  deriving Repr, Inhabited, BEq

@[no_expose] def diffSymbol : OMSymbol := ⟨"calculus1", "diff"⟩

@[no_expose] def lambdaSymbol : OMSymbol := ⟨"fns1", "lambda"⟩

@[no_expose] def limitSymbol : OMSymbol := ⟨"limit1", "limit"⟩

@[no_expose] def bothSidesSymbol : OMSymbol := ⟨"limit1", "both_sides"⟩

@[no_expose] def intSymbol : OMSymbol := ⟨"calculus1", "int"⟩

def CRule.symbols (r : CRule) : List OMSymbol :=
  let shape := match r.shape with
    | .deriv => [diffSymbol, lambdaSymbol]
    | .limit => [limitSymbol, bothSidesSymbol, lambdaSymbol]
    | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
      [intSymbol, lambdaSymbol]
  (shape ++ r.point.symbols.filter (fun _ => r.shape == .limit) ++ r.body.symbols ++
    r.result.symbols ++ (r.conditions.map Cond.symbols).flatten ++
    (r.integrals.map (·.2.symbols)).flatten ++ (r.substs.map (·.2.symbols)).flatten ++
    ((r.excluded ++ r.offCutReal ++ r.offCutComplex).map Expr.symbols).flatten).eraseDups

/-- Well-formedness: the body only mentions the bound variable and
independent metavariables, the result only variables of the body, and the
bound variable is not a metavariable of the point. -/
def CRule.wellFormed (r : CRule) : Bool :=
  r.body.varList.all (fun n => n = r.x ∨ n ∈ r.independent) &&
    r.result.varList.all (fun n => n = r.x ∨ n ∈ r.body.varList) &&
    !(r.point.varList.contains r.x) && !(r.independent.contains r.x)

/-- Conditions only constrain independent metavariables, so they never
mention the bound variable, and only antiderivative rules have conditions. -/
def CRule.conditionsOk (r : CRule) : Bool :=
  r.conditions.all (fun c => c.vars.all (· ∈ r.independent)) &&
    (r.shape == .deriv || r.shape == .antideriv || r.shape == .antiderivRec ||
      r.shape == .antiderivShared ||
      r.shape == .antiderivSubst || r.conditions.isEmpty)

/-- Excluded points belong to antiderivative rules, and each expression mentions the bound
variable, and otherwise independent metavariables only. -/
def CRule.excludedOk (r : CRule) : Bool :=
  r.excluded.isEmpty || (r.shape != .deriv && r.shape != .limit &&
    r.excluded.all fun e => e.varList.contains r.x &&
      e.varList.all (fun n => n = r.x ∨ n ∈ r.independent))

/-- Branch cuts belong to antiderivative rules, and each expression mentions the bound variable,
and otherwise independent metavariables only. -/
def CRule.offCutOk (r : CRule) : Bool :=
  (r.offCutReal ++ r.offCutComplex).isEmpty || (r.shape != .deriv && r.shape != .limit &&
    (r.offCutReal ++ r.offCutComplex).all fun e => e.varList.contains r.x &&
      e.varList.all (fun n => n = r.x ∨ n ∈ r.independent))

/-- The hole variables of the residual integrals. -/
def CRule.holes (r : CRule) : List String := r.integrals.map (·.1)

/-- Well-formedness of a recursive antiderivative rule: distinct holes that
are neither the bound variable nor variables of the body; the body as in
`wellFormed`; the result mentions the bound variable, body variables and
holes; each integrand mentions the bound variable and independent
metavariables only.  Other rules have no integrals. -/
def CRule.recOk (r : CRule) : Bool :=
  if r.shape == .antiderivShared then
    !r.holes.isEmpty && r.holes.eraseDups.length == r.holes.length &&
      r.holes.all (fun h => h != r.x && !r.body.varList.contains h) &&
      r.body.varList.all (fun n => n = r.x ∨ n ∈ r.independent) &&
      !(r.independent.contains r.x) &&
      r.result.varList.all (fun n => n = r.x ∨ n ∈ r.body.varList ∨ n ∈ r.holes) &&
      -- integrand `i` mentions the bound variable, independent metavariables
      -- and the holes of earlier integrals only
      ((List.range r.integrals.length).zip r.integrals).all (fun (i, (_, H)) =>
        H.varList.all (fun n => n = r.x ∨ n ∈ r.independent ∨ n ∈ r.holes.take i)) &&
      r.substs.isEmpty
  else if r.shape == .antiderivRec || r.shape == .antiderivSubst then
    !r.holes.isEmpty && r.holes.eraseDups.length == r.holes.length &&
      r.holes.all (fun h => h != r.x && !r.body.varList.contains h) &&
      r.body.varList.all (fun n => n = r.x ∨ n ∈ r.independent) &&
      !(r.independent.contains r.x) &&
      r.result.varList.all (fun n => n = r.x ∨ n ∈ r.body.varList ∨ n ∈ r.holes) &&
      r.integrals.all (fun (_, H) => H.varList.all (fun n => n = r.x ∨ n ∈ r.independent)) &&
      -- substitutions: listed holes, at most once each, each `g` in the bound
      -- variable and independent metavariables; only `antiderivSubst` has any
      r.substs.all (fun (h, g) => r.holes.contains h &&
        g.varList.all (fun n => n = r.x ∨ n ∈ r.independent)) &&
      (r.substs.map (·.1)).eraseDups.length == r.substs.length &&
      (r.shape == .antiderivSubst) == !r.substs.isEmpty
  else r.integrals.isEmpty && r.substs.isEmpty

/-- The rule needs no core v2 statement: no core v2 constructor in its body, point, result,
conditions and residual integrands, no shared integrals, and no excluded points or branch cuts. -/
def CRule.isV1 (r : CRule) : Bool :=
  r.body.isV1 && r.point.isV1 && r.result.isV1 &&
    r.integrals.all (·.2.isV1) && r.substs.all (·.2.isV1) &&
    r.conditions.all Cond.isV1 && r.shape != .antiderivShared &&
    r.excluded.isEmpty && r.offCutReal.isEmpty && r.offCutComplex.isEmpty

/-- The head symbols a rule uses (heads, binder heads and predicate heads). -/
def CRule.headSymbols (r : CRule) : List OMSymbol :=
  (r.body.headSymbols ++ r.point.headSymbols ++ r.result.headSymbols ++
    (r.integrals.flatMap (·.2.headSymbols)) ++ (r.substs.flatMap (·.2.headSymbols)) ++
    (r.conditions.flatMap Cond.headSymbols) ++
    ((r.excluded ++ r.offCutReal ++ r.offCutComplex).flatMap Expr.headSymbols)).eraseDups

abbrev Helpers.x : Expr := .var "x"

open OSR.Calculus.Helpers

abbrev Helpers.sin (e : Expr) : Expr := .app1 .sin e

abbrev Helpers.cos (e : Expr) : Expr := .app1 .cos e

abbrev Helpers.tan (e : Expr) : Expr := .app1 .tan e

abbrev Helpers.exp (e : Expr) : Expr := .app1 .exp e

abbrev Helpers.ln (e : Expr) : Expr := .app1 .ln e

abbrev Helpers.arctan (e : Expr) : Expr := .app1 .arctan e

abbrev Helpers.f1 (o : Op1) (e : Expr) : Expr := .app1 o e

abbrev Helpers.root2 (e : Expr) : Expr := .app2 .root e (.int 2)

abbrev Helpers.mone : Expr := .int (-1)

abbrev Helpers.add (a b : Expr) : Expr := .app2 .add a b

abbrev Helpers.sub (a b : Expr) : Expr := .app2 .sub a b

abbrev Helpers.mul (a b : Expr) : Expr := .app2 .mul a b

abbrev Helpers.div (a b : Expr) : Expr := .app2 .div a b

abbrev Helpers.sq (e : Expr) : Expr := .pow e (.int 2)

abbrev Helpers.one : Expr := .int 1

def Helpers.repo : String := "OpenSymbolicRules/Calculus"

def Helpers.rev : String := "eb9eb87aa7ffcd6dd7da055fa6b6d87f35f840da"

def Helpers.migrated (legacy : String) : Provenance :=
  { method := .derived,
    sources := [{ name := repo, locator := legacy, revision := some rev, license := some "MIT" }] }

/-- A calculus rule with its proofs. -/
structure CEntry where
  rule : CRule
  ruleDecl : Lean.Name
  proofs : List (Domain × Lean.Name)
  unproved : List Domain := []
  /-- Theorems refuting `CRule.Holds rule d`, per domain. -/
  counterexamples : List (Domain × Lean.Name) := []
  findings : List String := []
  deriving Repr, Inhabited

end OSR.Calculus
