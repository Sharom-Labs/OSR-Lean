module

public import OSR.Core.OMObject
public import OSR.Core.Rule

@[expose] public section

/-!
# Boolean formulas and rules: data types, OpenMath objects, and the reference rewriter

Meanings and proofs are in `OSR.LogicCore`.
-/

namespace OSR.Logic

open OSR

/-- Binary connectives. -/
inductive BooleanOperator where
  | and | or | implies | equivalent | nand | nor | xor | xnor
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Propositional formulas. -/
inductive BooleanExpression where
  | var (name : String)
  | tt
  | ff
  | not (a : BooleanExpression)
  | bin (op : BooleanOperator) (a b : BooleanExpression)
  /-- `quant1#forall` over the truth values. -/
  | all (x : String) (body : BooleanExpression)
  /-- `quant1#exists` over the truth values. -/
  | ex (x : String) (body : BooleanExpression)
  deriving DecidableEq, Repr, Inhabited, BEq

def BooleanOperator.symbol : BooleanOperator → OpenMathSymbol
  | .and => ⟨"logic1", "and"⟩
  | .or => ⟨"logic1", "or"⟩
  | .implies => ⟨"logic1", "implies"⟩
  | .equivalent => ⟨"logic1", "equivalent"⟩
  | .nand => ⟨"logic1", "nand"⟩
  | .nor => ⟨"logic1", "nor"⟩
  | .xor => ⟨"logic1", "xor"⟩
  | .xnor => ⟨"logic1", "xnor"⟩

def notSymbol : OpenMathSymbol := ⟨"logic1", "not"⟩

def trueSymbol : OpenMathSymbol := ⟨"logic1", "true"⟩

def falseSymbol : OpenMathSymbol := ⟨"logic1", "false"⟩

def forallSymbol : OpenMathSymbol := ⟨"quant1", "forall"⟩

def existsSymbol : OpenMathSymbol := ⟨"quant1", "exists"⟩

namespace BooleanExpression

/-- Rename the bound variables. -/
def renameBoundVariables (ν : String → String) : BooleanExpression → BooleanExpression
  | .var n => .var n
  | .tt => .tt
  | .ff => .ff
  | .not a => .not (a.renameBoundVariables ν)
  | .bin o a b => .bin o (a.renameBoundVariables ν) (b.renameBoundVariables ν)
  | .all x b => .all (ν x) (b.renameBoundVariables ν)
  | .ex x b => .ex (ν x) (b.renameBoundVariables ν)

/-- Variables and bound variables, in first-occurrence order. -/
def vars : BooleanExpression → List String
  | .var n => [n]
  | .tt | .ff => []
  | .not a => a.vars
  | .bin _ a b => (a.vars ++ b.vars).eraseDups
  | .all x b | .ex x b => (x :: b.vars).eraseDups

def symbols : BooleanExpression → List OpenMathSymbol
  | .var _ => []
  | .tt => [trueSymbol]
  | .ff => [falseSymbol]
  | .not a => (notSymbol :: a.symbols).eraseDups
  | .bin o a b => (o.symbol :: a.symbols ++ b.symbols).eraseDups
  | .all _ b => (forallSymbol :: b.symbols).eraseDups
  | .ex _ b => (existsSymbol :: b.symbols).eraseDups

/-- The OpenMath object of a formula. -/
def toOpenMath : BooleanExpression → OpenMathObject
  | .var n => .omv n
  | .tt => .oms trueSymbol
  | .ff => .oms falseSymbol
  | .not a => .oma notSymbol [a.toOpenMath]
  | .bin o a b => .oma o.symbol [a.toOpenMath, b.toOpenMath]
  | .all x b => .ombind forallSymbol [x] b.toOpenMath
  | .ex x b => .ombind existsSymbol [x] b.toOpenMath

/-- The formula in the OpenMath 2.0 JSON encoding. -/
def toOpenMathJson (e : BooleanExpression) : Lean.Json := e.toOpenMath.toJson

end BooleanExpression

def decodeBOp (s : OpenMathSymbol) : Option BooleanOperator :=
  if s = ⟨"logic1", "and"⟩ then some .and
  else if s = ⟨"logic1", "or"⟩ then some .or
  else if s = ⟨"logic1", "implies"⟩ then some .implies
  else if s = ⟨"logic1", "equivalent"⟩ then some .equivalent
  else if s = ⟨"logic1", "nand"⟩ then some .nand
  else if s = ⟨"logic1", "nor"⟩ then some .nor
  else if s = ⟨"logic1", "xor"⟩ then some .xor
  else if s = ⟨"logic1", "xnor"⟩ then some .xnor
  else none

/-- Read an object as a formula, using only symbol identities and arities. -/
def decodeFormula : OpenMathObject → Option BooleanExpression
  | .omv n => some (.var n)
  | .oms s =>
    if s = trueSymbol then some .tt else if s = falseSymbol then some .ff else none
  | .oma h [a] => if h = notSymbol then (decodeFormula a).map .not else none
  | .oma h [a, b] => do
    let o ← decodeBOp h
    return .bin o (← decodeFormula a) (← decodeFormula b)
  | .ombind q [x] body =>
    if q = forallSymbol then (decodeFormula body).map (.all x)
    else if q = existsSymbol then (decodeFormula body).map (.ex x)
    else none
  | _ => none

/-- A Boolean rewrite rule. -/
structure BooleanRule where
  id : String
  legacyId : Option String := none
  vars : List String
  lhs : BooleanExpression
  rhs : BooleanExpression
  profiles : List String
  priority : Nat
  description : String
  provenance : Provenance
  /-- Matching constraints: `(p, x)` means that the subterm matched by `p` must
  not mention the variable bound by the binder `x` ("p free of x", v0.1
  `FreeQ`).  This is a constraint on the match, like the treatment of bound
  variables, not a mathematical condition. -/
  independent : List (String × String) := []
  deriving Repr, Inhabited, BEq

def BooleanRule.symbols (r : BooleanRule) : List OpenMathSymbol := (r.lhs.symbols ++ r.rhs.symbols).eraseDups

/-- Free variables of a formula. -/
def BooleanExpression.free : BooleanExpression → List String
  | .var n => [n]
  | .tt | .ff => []
  | .not a => a.free
  | .bin _ a b => a.free ++ b.free
  | .all x b | .ex x b => b.free.filter (· ≠ x)

abbrev BooleanSubstitution := List (String × BooleanExpression)

namespace BooleanSubstitution

def find? : BooleanSubstitution → String → Option BooleanExpression
  | [], _ => none
  | (k, v) :: σ, n => if k = n then some v else find? σ n

def apply (σ : BooleanSubstitution) (n : String) : BooleanExpression := (σ.find? n).getD (.var n)

end BooleanSubstitution

/-- The name a substitution gives a bound variable. -/
def BooleanSubstitution.boundVariableName (σ : BooleanSubstitution) (x : String) : String :=
  match σ.find? x with
  | some (.var y) => y
  | _ => x

def BooleanExpression.subst (σ : BooleanSubstitution) : BooleanExpression → BooleanExpression
  | .var n => σ.apply n
  | .tt => .tt
  | .ff => .ff
  | .not a => .not (a.subst σ)
  | .bin o a b => .bin o (a.subst σ) (b.subst σ)
  | .all x b => .all (σ.boundVariableName x) (b.subst σ)
  | .ex x b => .ex (σ.boundVariableName x) (b.subst σ)

def matchAux : BooleanExpression → BooleanExpression → BooleanSubstitution → Option BooleanSubstitution
  | .var n, e, σ =>
    match σ.find? n with
    | some e' => if e' = e then some σ else none
    | none => some ((n, e) :: σ)
  | .tt, .tt, σ => some σ
  | .ff, .ff, σ => some σ
  | .not a, .not a', σ => matchAux a a' σ
  | .bin o a b, .bin o' a' b', σ =>
    if o = o' then
      match matchAux a a' σ with
      | some σ₁ => matchAux b b' σ₁
      | none => none
    else none
  | .all x b, .all y b', σ =>
    match σ.find? x with
    | some e => if e = .var y then matchAux b b' σ else none
    | none => matchAux b b' ((x, .var y) :: σ)
  | .ex x b, .ex y b', σ =>
    match σ.find? x with
    | some e => if e = .var y then matchAux b b' σ else none
    | none => matchAux b b' ((x, .var y) :: σ)
  | _, _, _ => none

def matchExpr (p e : BooleanExpression) : Option BooleanSubstitution := matchAux p e []

/-- The independence constraints of a rule hold for a match. -/
def matchRespectsIndependence (r : BooleanRule) (σ : BooleanSubstitution) : Bool :=
  r.independent.all fun q => σ.boundVariableName q.2 ∉ (σ.apply q.1).free

def rootRewrite : List BooleanRule → BooleanExpression → Option (String × BooleanExpression)
  | [], _ => none
  | r :: rs, e =>
    match matchExpr r.lhs e with
    | some σ => if matchRespectsIndependence r σ then some (r.id, r.rhs.subst σ) else rootRewrite rs e
    | none => rootRewrite rs e

def rewriteStep (rules : List BooleanRule) : BooleanExpression → Option (String × BooleanExpression)
  | .not a =>
    match rootRewrite rules (.not a) with
    | some s => some s
    | none =>
      match rewriteStep rules a with
      | some s => some (s.1, .not s.2)
      | none => none
  | .bin o a b =>
    match rootRewrite rules (.bin o a b) with
    | some s => some s
    | none =>
      match rewriteStep rules a with
      | some s => some (s.1, .bin o s.2 b)
      | none =>
        match rewriteStep rules b with
        | some s => some (s.1, .bin o a s.2)
        | none => none
  | .all x b =>
    match rootRewrite rules (.all x b) with
    | some s => some s
    | none =>
      match rewriteStep rules b with
      | some s => some (s.1, .all x s.2)
      | none => none
  | .ex x b =>
    match rootRewrite rules (.ex x b) with
    | some s => some s
    | none =>
      match rewriteStep rules b with
      | some s => some (s.1, .ex x s.2)
      | none => none
  | e => rootRewrite rules e

structure BooleanNormalization where
  result : BooleanExpression
  trace : List String
  normal : Bool
  deriving Repr, Inhabited, BEq

def normalize (rules : List BooleanRule) : Nat → BooleanExpression → BooleanNormalization
  | 0, e => ⟨e, [], (rewriteStep rules e).isNone⟩
  | fuel + 1, e =>
    match rewriteStep rules e with
    | none => ⟨e, [], true⟩
    | some (id, e') =>
      let n := normalize rules fuel e'
      ⟨n.result, id :: n.trace, n.normal⟩

end OSR.Logic
