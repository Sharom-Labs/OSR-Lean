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
inductive RuleShape where
  | deriv
  | limit
  | antideriv
  /-- An antiderivative whose result contains residual integrals. -/
  | antiderivRec
  /-- An antiderivative whose result contains residual integrals, some of them
  evaluated at an expression of the bound variable (v0.1 `Substitution`). -/
  | antiderivSubst
  /-- An antiderivative whose residual integrals may use the holes of earlier
  ones (core v2: RUBI's `With`/`Module` locals bound to a residual integral and
  used again).  The integrals are listed in order; integrand `i` may mention
  the holes of integrals `0 … i-1`. -/
  | antiderivShared
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A calculus rule. -/
structure CalculusRule where
  id : String
  legacyId : Option String := none
  shape : RuleShape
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
  conditions : List Condition := []
  /-- Residual integrals (`antiderivRec` only): a hole variable of the result
  and the integrand `H`; the hole stands for `int(λx. H)(x)`. -/
  integrals : List (String × Expr) := []
  /-- Substitutions (`antiderivSubst` only): a hole `h` listed with `g` stands
  for `int(λx. H)(g)`, an antiderivative of `H` evaluated at `g` (v0.1
  `Substitution[Int[H, x], x, g]`); a hole not listed stands for `int(λx. H)(x)`. -/
  substs : List (String × Expr) := []
  /-- Excluded points (antiderivative rules only): the rule claims nothing where one of these
  expressions in the bound variable is `0`.  Read by the core v2 statements only
  (`CalculusRule.HoldsX`, `CalculusRule.HoldsFX`), which also demand that the excluded points are isolated. -/
  excluded : List Expr := []
  /-- Branch cuts over ℝ (antiderivative rules only): the rule claims nothing near points where one
  of these expressions in the bound variable is not positive, or undefined.  Read by
  `CalculusRule.HoldsFX` only, which also demands that enough is left (`BranchCutsLeaveAPoint`). -/
  offCutReal : List Expr := []
  /-- Branch cuts over ℂ: the same for points where one of these expressions is `0`, a negative real
  number, or undefined (`BranchCutsAreThin`). -/
  offCutComplex : List Expr := []
  deriving Repr, Inhabited, BEq

@[no_expose] def diffSymbol : OpenMathSymbol := ⟨"calculus1", "diff"⟩

@[no_expose] def lambdaSymbol : OpenMathSymbol := ⟨"fns1", "lambda"⟩

@[no_expose] def limitSymbol : OpenMathSymbol := ⟨"limit1", "limit"⟩

@[no_expose] def bothSidesSymbol : OpenMathSymbol := ⟨"limit1", "both_sides"⟩

@[no_expose] def intSymbol : OpenMathSymbol := ⟨"calculus1", "int"⟩

def CalculusRule.symbols (r : CalculusRule) : List OpenMathSymbol :=
  let shape := match r.shape with
    | .deriv => [diffSymbol, lambdaSymbol]
    | .limit => [limitSymbol, bothSidesSymbol, lambdaSymbol]
    | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
      [intSymbol, lambdaSymbol]
  (shape ++ r.point.symbols.filter (fun _ => r.shape == .limit) ++ r.body.symbols ++
    r.result.symbols ++ (r.conditions.map Condition.symbols).flatten ++
    (r.integrals.map (·.2.symbols)).flatten ++ (r.substs.map (·.2.symbols)).flatten ++
    ((r.excluded ++ r.offCutReal ++ r.offCutComplex).map Expr.symbols).flatten).eraseDups

/-- Well-formedness: the body only mentions the bound variable and
independent metavariables, the result only variables of the body, and the
bound variable is not a metavariable of the point. -/
def CalculusRule.wellFormed (r : CalculusRule) : Bool :=
  r.body.varList.all (fun n => n = r.x ∨ n ∈ r.independent) &&
    r.result.varList.all (fun n => n = r.x ∨ n ∈ r.body.varList) &&
    !(r.point.varList.contains r.x) && !(r.independent.contains r.x)

/-- Conditions only constrain independent metavariables, so they never
mention the bound variable, and only antiderivative rules have conditions. -/
def CalculusRule.conditionsWellFormed (r : CalculusRule) : Bool :=
  r.conditions.all (fun c => c.vars.all (· ∈ r.independent)) &&
    (r.shape == .deriv || r.shape == .antideriv || r.shape == .antiderivRec ||
      r.shape == .antiderivShared ||
      r.shape == .antiderivSubst || r.conditions.isEmpty)

/-- Excluded points belong to antiderivative rules, and each expression mentions the bound
variable, and otherwise independent metavariables only. -/
def CalculusRule.excludedPointsWellFormed (r : CalculusRule) : Bool :=
  r.excluded.isEmpty || (r.shape != .deriv && r.shape != .limit &&
    r.excluded.all fun e => e.varList.contains r.x &&
      e.varList.all (fun n => n = r.x ∨ n ∈ r.independent))

/-- Branch cuts belong to antiderivative rules, and each expression mentions the bound variable,
and otherwise independent metavariables only. -/
def CalculusRule.branchCutsWellFormed (r : CalculusRule) : Bool :=
  (r.offCutReal ++ r.offCutComplex).isEmpty || (r.shape != .deriv && r.shape != .limit &&
    (r.offCutReal ++ r.offCutComplex).all fun e => e.varList.contains r.x &&
      e.varList.all (fun n => n = r.x ∨ n ∈ r.independent))

/-- The hole variables of the residual integrals. -/
def CalculusRule.residualIntegralHoles (r : CalculusRule) : List String := r.integrals.map (·.1)

/-- Well-formedness of a recursive antiderivative rule: distinct holes that
are neither the bound variable nor variables of the body; the body as in
`wellFormed`; the result mentions the bound variable, body variables and
holes; each integrand mentions the bound variable and independent
metavariables only.  Other rules have no integrals. -/
def CalculusRule.residualIntegralsWellFormed (r : CalculusRule) : Bool :=
  if r.shape == .antiderivShared then
    !r.residualIntegralHoles.isEmpty && r.residualIntegralHoles.eraseDups.length == r.residualIntegralHoles.length &&
      r.residualIntegralHoles.all (fun h => h != r.x && !r.body.varList.contains h) &&
      r.body.varList.all (fun n => n = r.x ∨ n ∈ r.independent) &&
      !(r.independent.contains r.x) &&
      r.result.varList.all (fun n => n = r.x ∨ n ∈ r.body.varList ∨ n ∈ r.residualIntegralHoles) &&
      -- integrand `i` mentions the bound variable, independent metavariables
      -- and the holes of earlier integrals only
      ((List.range r.integrals.length).zip r.integrals).all (fun (i, (_, H)) =>
        H.varList.all (fun n => n = r.x ∨ n ∈ r.independent ∨ n ∈ r.residualIntegralHoles.take i)) &&
      r.substs.isEmpty
  else if r.shape == .antiderivRec || r.shape == .antiderivSubst then
    !r.residualIntegralHoles.isEmpty && r.residualIntegralHoles.eraseDups.length == r.residualIntegralHoles.length &&
      r.residualIntegralHoles.all (fun h => h != r.x && !r.body.varList.contains h) &&
      r.body.varList.all (fun n => n = r.x ∨ n ∈ r.independent) &&
      !(r.independent.contains r.x) &&
      r.result.varList.all (fun n => n = r.x ∨ n ∈ r.body.varList ∨ n ∈ r.residualIntegralHoles) &&
      r.integrals.all (fun (_, H) => H.varList.all (fun n => n = r.x ∨ n ∈ r.independent)) &&
      -- substitutions: listed holes, at most once each, each `g` in the bound
      -- variable and independent metavariables; only `antiderivSubst` has any
      r.substs.all (fun (h, g) => r.residualIntegralHoles.contains h &&
        g.varList.all (fun n => n = r.x ∨ n ∈ r.independent)) &&
      (r.substs.map (·.1)).eraseDups.length == r.substs.length &&
      (r.shape == .antiderivSubst) == !r.substs.isEmpty
  else r.integrals.isEmpty && r.substs.isEmpty

/-- The rule needs no core v2 statement: no core v2 constructor in its body, point, result,
conditions and residual integrands, no shared integrals, and no excluded points or branch cuts. -/
def CalculusRule.isV1 (r : CalculusRule) : Bool :=
  r.body.isV1 && r.point.isV1 && r.result.isV1 &&
    r.integrals.all (·.2.isV1) && r.substs.all (·.2.isV1) &&
    r.conditions.all Condition.isV1 && r.shape != .antiderivShared &&
    r.excluded.isEmpty && r.offCutReal.isEmpty && r.offCutComplex.isEmpty

/-- The head symbols a rule uses (heads, binder heads and predicate heads). -/
def CalculusRule.headSymbols (r : CalculusRule) : List OpenMathSymbol :=
  (r.body.headSymbols ++ r.point.headSymbols ++ r.result.headSymbols ++
    (r.integrals.flatMap (·.2.headSymbols)) ++ (r.substs.flatMap (·.2.headSymbols)) ++
    (r.conditions.flatMap Condition.headSymbols) ++
    ((r.excluded ++ r.offCutReal ++ r.offCutComplex).flatMap Expr.headSymbols)).eraseDups

abbrev variableX : Expr := .var "x"

open OSR.Calculus

abbrev sineExpression (e : Expr) : Expr := .app1 .sin e

abbrev cosineExpression (e : Expr) : Expr := .app1 .cos e

abbrev tangentExpression (e : Expr) : Expr := .app1 .tan e

abbrev exponentialExpression (e : Expr) : Expr := .app1 .exp e

abbrev logarithmExpression (e : Expr) : Expr := .app1 .ln e

abbrev arctangentExpression (e : Expr) : Expr := .app1 .arctan e

abbrev unaryExpression (o : UnaryOperation) (e : Expr) : Expr := .app1 o e

abbrev squareRootExpression (e : Expr) : Expr := .app2 .root e (.int 2)

abbrev integerNegativeOne : Expr := .int (-1)

abbrev sumExpression (a b : Expr) : Expr := .app2 .add a b

abbrev differenceExpression (a b : Expr) : Expr := .app2 .sub a b

abbrev productExpression (a b : Expr) : Expr := .app2 .mul a b

abbrev quotientExpression (a b : Expr) : Expr := .app2 .div a b

abbrev squareExpression (e : Expr) : Expr := .pow e (.int 2)

abbrev integerOne : Expr := .int 1

def calculusRulesRepository : String := "OpenSymbolicRules/Calculus"

def calculusRulesRevision : String := "eb9eb87aa7ffcd6dd7da055fa6b6d87f35f840da"

def provenanceFromCalculusRulesAndRubi (legacy : String) : Provenance :=
  { method := .derived,
    sources := [{ name := calculusRulesRepository, locator := legacy, revision := some calculusRulesRevision, license := some "MIT" }] }

/-- A calculus rule with its proofs. -/
structure CalculusCatalogEntry where
  rule : CalculusRule
  ruleDecl : Lean.Name
  proofs : List (Domain × Lean.Name)
  unproved : List Domain := []
  /-- Theorems refuting `CalculusRule.Holds rule d`, per domain. -/
  counterexamples : List (Domain × Lean.Name) := []
  findings : List String := []
  deriving Repr, Inhabited

end OSR.Calculus
