module

public import OSR.Core.Rule

@[expose] public section

/-!
# Reference rewriter: matching, substitution, and rewriting

The functions only; their soundness is proved in `OSR.Rewrite`.
-/

namespace OSR

/-- A substitution: an association list from variable names to expressions.
Unassigned variables are left unchanged. -/
abbrev Substitution := List (String × Expr)

namespace Substitution

/-- The binding of a variable, if any (first match). -/
def find? : Substitution → String → Option Expr
  | [], _ => none
  | (k, v) :: s, n => if k = n then some v else find? s n

/-- The expression substituted for a variable. -/
def apply (σ : Substitution) (n : String) : Expr := (σ.find? n).getD (.var n)

/-- A name not in `avoid`: a run of `v` longer than every name in it. -/
def fresh (avoid : List String) : String :=
  String.ofList (List.replicate (avoid.foldr (fun s m => max s.length m) 0 + 1) 'v')

end Substitution

namespace Expr

/-- Variable occurrences, with repetitions, left to right.  The bound variable
of a binder head is not free in its bodies. -/
def varList : Expr → List String
  | .var n => [n]
  | .int _ | .const _ | .nil => []
  | .app1 _ a => a.varList
  | .app2 _ a b => a.varList ++ b.varList
  | .pow a e => a.varList ++ e.varList
  | .cons a r => a.varList ++ r.varList
  | .head _ a | .fn _ a => a.varList
  | .bind _ x b a => (b.varList.filter (· != x)) ++ a.varList

/-- The names a renamed bound variable of `bind _ x b _` must avoid under `σ`:
the variables of the images of the bodies' free variables. -/
def namesToAvoidUnderBinder (σ : Substitution) (x : String) (b : Expr) : List String :=
  (b.varList.filter (· != x)).flatMap fun n => (σ.apply n).varList

mutual
/-- Simultaneous substitution of variables.  Under a binder head the bound
variable is renamed to a fresh one (`Substitution.fresh`), so no image is captured. -/
def subst (σ : Substitution) : Expr → Expr
  | .var n => σ.apply n
  | .int z => .int z
  | .const c => .const c
  | .app1 o a => .app1 o (a.subst σ)
  | .app2 o a b => .app2 o (a.subst σ) (b.subst σ)
  | .pow a e => .pow (a.subst σ) (e.subst σ)
  | .nil => .nil
  | .cons a r => .cons (a.subst σ) (r.substituteInArguments σ)
  | .head s a => .head s (a.substituteInArguments σ)
  | .fn f a => .fn f (a.substituteInArguments σ)
  | .bind s x b a =>
    .bind s (Substitution.fresh (namesToAvoidUnderBinder σ x b))
      (b.substituteInArguments ((x, .var (Substitution.fresh (namesToAvoidUnderBinder σ x b))) :: σ)) (a.substituteInArguments σ)

/-- Substitution in the elements of an argument list.  A tail that is not a
list is left as it is: it is not a list of arguments, and has no value. -/
def substituteInArguments (σ : Substitution) : Expr → Expr
  | .nil => .nil
  | .cons a r => .cons (a.subst σ) (r.substituteInArguments σ)
  | e => e
end

end Expr

/-- Syntactic matching of a pattern against an expression, extending `σ`. -/
def matchExprExtending : Expr → Expr → Substitution → Option Substitution
  | .var n, e, σ =>
    match σ.find? n with
    | some e' => if e' = e then some σ else none
    | none => some ((n, e) :: σ)
  | .int z, .int z', σ => if z = z' then some σ else none
  | .const c, .const c', σ => if c = c' then some σ else none
  | .app1 o a, .app1 o' a', σ => if o = o' then matchExprExtending a a' σ else none
  | .app2 o a b, .app2 o' a' b', σ =>
    if o = o' then
      match matchExprExtending a a' σ with
      | some σ₁ => matchExprExtending b b' σ₁
      | none => none
    else none
  | .pow a e, .pow a' e', σ =>
    match matchExprExtending a a' σ with
    | some σ₁ => matchExprExtending e e' σ₁
    | none => none
  | _, _, _ => none

/-- Match a pattern against an expression from the empty substitution. -/
def matchExpr (p e : Expr) : Option Substitution := matchExprExtending p e []

/-- The replacement only uses variables bound by the pattern. -/
def Rule.rhsClosed (r : Rule) : Bool :=
  r.rhs.varList.all (· ∈ r.lhs.varList)

/-- Rewrite at the root with the first unconditional rule whose pattern
matches.  Returns the rule id and the result. -/
def rootRewrite : List Rule → Expr → Option (String × Expr)
  | [], _ => none
  | r :: rs, e =>
    if r.conditions.isEmpty then
      match matchExpr r.lhs e with
      | some σ => some (r.id, r.rhs.subst σ)
      | none => rootRewrite rs e
    else rootRewrite rs e

/-- One outermost-leftmost rewrite step. -/
def rewriteStep (rules : List Rule) : Expr → Option (String × Expr)
  | .app1 o a =>
    match rootRewrite rules (.app1 o a) with
    | some s => some s
    | none =>
      match rewriteStep rules a with
      | some s => some (s.1, .app1 o s.2)
      | none => none
  | .app2 o a b =>
    match rootRewrite rules (.app2 o a b) with
    | some s => some s
    | none =>
      match rewriteStep rules a with
      | some s => some (s.1, .app2 o s.2 b)
      | none =>
        match rewriteStep rules b with
        | some s => some (s.1, .app2 o a s.2)
        | none => none
  | .pow a b =>
    match rootRewrite rules (.pow a b) with
    | some s => some s
    | none =>
      match rewriteStep rules a with
      | some s => some (s.1, .pow s.2 b)
      | none =>
        match rewriteStep rules b with
        | some s => some (s.1, .pow a s.2)
        | none => none
  | e => rootRewrite rules e

/-- Outcome of `normalize`. -/
structure Normalization where
  /-- The last expression reached. -/
  result : Expr
  /-- Ids of the rules applied, in order. -/
  trace : List String
  /-- Whether `result` is a normal form (no rule applies). -/
  normal : Bool
  deriving Repr, Inhabited, BEq

/-- Rewrite until a normal form is reached or `fuel` steps are spent. -/
def normalize (rules : List Rule) : Nat → Expr → Normalization
  | 0, e => ⟨e, [], (rewriteStep rules e).isNone⟩
  | fuel + 1, e =>
    match rewriteStep rules e with
    | none => ⟨e, [], true⟩
    | some (id, e') =>
      let n := normalize rules fuel e'
      ⟨n.result, id :: n.trace, n.normal⟩

end OSR
