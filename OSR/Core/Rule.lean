module

public import OSR.Core.Expr

@[expose] public section

/-!
# Conditions, provenance, and rules: the data types and their syntactic functions
-/

namespace OSR

/-- An explicit side condition of a rule. -/
inductive Condition where
  /-- The two expressions are defined and have different values. -/
  | ne (a b : Expr)
  /-- The two expressions are defined and the first is greater than the second
  (`relation1#gt`). -/
  | gt (a b : Expr)
  /-- The two expressions are defined and have equal values (`relation1#eq`). -/
  | eq (a b : Expr)
  /-- The expression is defined and an integer (`set1#in` with `setname1#Z`). -/
  | int (a : Expr)
  /-- The two expressions are defined and the first is greater than or equal to
  the second (`relation1#geq`; RUBI's `GeQ`, `LeQ`, `Not[LtQ]`, `Not[GtQ]`). -/
  | ge (a b : Expr)
  /-- One of the two conditions holds (`logic1#or`; RUBI's `Or`). -/
  | or (c d : Condition)
  /-- The expression is defined and not an integer (`set1#notin` with
  `setname1#Z`; RUBI's `Not[IntegerQ[a]]`). -/
  | nint (a : Expr)
  /-- The expression is defined and a rational number (`set1#in` with
  `setname1#Q`; RUBI's `RationalQ[a]` on numbers). -/
  | rat (a : Expr)
  /-- The expression is defined and not a rational number (core v2; RUBI's
  `Not[RationalQ[a]]` read on values). -/
  | nrat (a : Expr)
  /-- The expression has a value (core v2, `osr1#defined`): it is defined, and nothing is said
  about the value. -/
  | defined (a : Expr)
  /-- A predicate head applied to functions of `x` and to values (core v2;
  `PolyQ[P, x]`, `FreeQ[u, x]` on compound `u`, functional `EqQ`). -/
  | pred (s : OpenMathSymbol) (x : String) (bodies args : Expr)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Condition

/-- Variables occurring in a condition. -/
def vars : Condition → List String
  | .ne a b | .gt a b | .eq a b | .ge a b => (a.vars ++ b.vars).eraseDups
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.vars
  | .or c d => (c.vars ++ d.vars).eraseDups
  | .pred s x b a => (Expr.bind s x b a).vars

/-- Whether the condition is in the v1 fragment. -/
def isV1 : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => a.isV1 && b.isV1
  | .int a | .nint a | .rat a => a.isV1
  | .or c d => c.isV1 && d.isV1
  | .nrat _ | .defined _ | .pred _ _ _ _ => false

/-- The head symbols of a condition (core v2). -/
def headSymbols : Condition → List OpenMathSymbol
  | .ne a b | .gt a b | .eq a b | .ge a b => (a.headSymbols ++ b.headSymbols).eraseDups
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.headSymbols
  | .or c d => (c.headSymbols ++ d.headSymbols).eraseDups
  | .pred s x b a => (Expr.bind s x b a).headSymbols

/-- OpenMath symbols occurring in a condition (`relation1#neq` included). -/
def symbols : Condition → List OpenMathSymbol
  | .ne a b => (⟨"relation1", "neq"⟩ :: a.symbols ++ b.symbols).eraseDups
  | .gt a b => (⟨"relation1", "gt"⟩ :: a.symbols ++ b.symbols).eraseDups
  | .eq a b => (⟨"relation1", "eq"⟩ :: a.symbols ++ b.symbols).eraseDups
  | .int a => (⟨"set1", "in"⟩ :: ⟨"setname1", "Z"⟩ :: a.symbols).eraseDups
  | .ge a b => (⟨"relation1", "geq"⟩ :: a.symbols ++ b.symbols).eraseDups
  | .or c d => (⟨"logic1", "or"⟩ :: c.symbols ++ d.symbols).eraseDups
  | .nint a => (⟨"set1", "notin"⟩ :: ⟨"setname1", "Z"⟩ :: a.symbols).eraseDups
  | .rat a => (⟨"set1", "in"⟩ :: ⟨"setname1", "Q"⟩ :: a.symbols).eraseDups
  | .nrat a => (⟨"set1", "notin"⟩ :: ⟨"setname1", "Q"⟩ :: a.symbols).eraseDups
  | .defined a => (⟨"osr1", "defined"⟩ :: a.symbols).eraseDups
  | .pred s x b a => (Expr.bind s x b a).symbols

end Condition

/-- How the rule was obtained. -/
inductive ProvenanceMethod where
  | authored
  | transcribed
  | converted
  | derived
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Stable key of a provenance method. -/
@[no_expose] def ProvenanceMethod.key : ProvenanceMethod → String
  | .authored => "authored"
  | .transcribed => "transcribed"
  | .converted => "converted"
  | .derived => "derived"

/-- A provenance source. -/
structure Source where
  name : String
  locator : String
  revision : Option String := none
  license : Option String := none
  deriving Repr, Inhabited, BEq

/-- Provenance of a rule. -/
structure Provenance where
  method : ProvenanceMethod
  sources : List Source
  deriving Repr, Inhabited, BEq

/-- An oriented rewrite rule with metadata. -/
structure Rule where
  /-- Canonical, dotted identifier, e.g. `trigonometry.pythagorean`. -/
  id : String
  /-- Identity of the corresponding OSR v0.1 rule, when migrated. -/
  legacyId : Option String := none
  /-- Variables bound by the rule, in declaration order. -/
  vars : List String
  lhs : Expr
  rhs : Expr
  conditions : List Condition := []
  /-- Rewrite profiles in which the rule participates. -/
  profiles : List String
  /-- Engine priority within a profile; lower values are tried first. -/
  priority : Nat
  description : String
  provenance : Provenance
  deriving Repr, Inhabited, BEq

namespace Rule

/-- OpenMath symbols used by the rule, in first-use order. -/
def symbols (r : Rule) : List OpenMathSymbol :=
  (r.lhs.symbols ++ r.rhs.symbols ++ (r.conditions.map Condition.symbols).flatten).eraseDups

/-- Structural problems that make a rule unusable as a rewrite.  The empty
list means the rule is well formed. -/
def wellFormed (r : Rule) : List String :=
  let lhsVars := r.lhs.vars
  let used := (lhsVars ++ r.rhs.vars ++ (r.conditions.map Condition.vars).flatten).eraseDups
  (if r.vars.eraseDups.length == r.vars.length then [] else ["duplicate variable declaration"]) ++
  (if r.lhs.isVar then ["pattern is a bare variable"] else []) ++
  (used.filter (· ∉ r.vars)).map (s!"undeclared variable {·}") ++
  (r.vars.filter (· ∉ lhsVars)).map (s!"variable {·} is not bound by the pattern") ++
  (if r.profiles.isEmpty then ["rule belongs to no profile"] else [])

end Rule

end OSR
