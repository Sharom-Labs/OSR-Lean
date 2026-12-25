module

public import OSR.Core.Calculus
import OSR.Core.Decide

@[expose] public section

/-!
# Reference rewriter for calculus rules: the functions

Their soundness is proved in `OSR.Calculus.Rewriter`.
-/

namespace OSR.Calculus

open OSR

/-- Terms the calculus rules act on. -/
inductive CalculusTerm where
  /-- `diff(λy. e)` -/
  | diff (y : String) (e : Expr)
  /-- `limit(a, both_sides, λy. e)` -/
  | limit (a : Expr) (y : String) (e : Expr)
  /-- `int(λy. e)` -/
  | integral (y : String) (e : Expr)
  /-- `λy. e` -/
  | lam (y : String) (e : Expr)
  /-- A value. -/
  | val (e : Expr)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The independence constraints hold for a match binding the bound
variable to `y`. -/
@[no_expose] def CalculusRule.matchRespectsIndependence (r : CalculusRule) (σ : Substitution) (y : String) : Bool :=
  r.independent.all fun c => y ∉ (σ.apply c).varList

/-- The conditions of a rule, substituted by a match, are closed and decided
true by exact rational arithmetic (`Condition.decide?`).  Vacuous for a rule
without conditions. -/
@[no_expose] def CalculusRule.conditionsDecidedTrue (r : CalculusRule) (σ : Substitution) : Bool :=
  r.conditions.all fun c => (c.subst σ).decide? == some true

/-- Apply a rule at the root: the input's bound variable replaces the rule's,
the limit point is matched, and the independence constraints are checked. -/
@[no_expose] def CalculusRule.apply? (r : CalculusRule) : CalculusTerm → Option CalculusTerm
  | .diff y e =>
    if r.shape = .deriv then
      match matchExprExtending r.body e [(r.x, .var y)] with
      | some σ =>
        if r.matchRespectsIndependence σ y && r.conditionsDecidedTrue σ then some (.lam y (r.result.subst σ)) else none
      | none => none
    else none
  | .limit a y e =>
    if r.shape = .limit then
      match matchExprExtending r.body e [(r.x, .var y)] with
      | some σ =>
        match matchExprExtending r.point a σ with
        | some σ' => if r.matchRespectsIndependence σ' y then some (.val (r.result.subst σ')) else none
        | none => none
      | none => none
    else none
  | .integral y e =>
    if r.shape = .antideriv then
      match matchExprExtending r.body e [(r.x, .var y)] with
      | some σ =>
        if r.matchRespectsIndependence σ y && r.conditionsDecidedTrue σ then some (.lam y (r.result.subst σ))
        else none
      | none => none
    else none
  | _ => none

/-- The first rule that applies, in priority order. -/
@[no_expose] def rewriteWithFirstMatchingRule : List CalculusRule → CalculusTerm → Option (String × CalculusTerm)
  | [], _ => none
  | r :: rs, t =>
    match r.apply? t with
    | some t' => some (r.id, t')
    | none => rewriteWithFirstMatchingRule rs t

end OSR.Calculus
