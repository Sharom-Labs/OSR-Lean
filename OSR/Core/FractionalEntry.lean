module

public import OSR.Core.Calculus

@[expose] public section

/-!
# Verification records of the fractional powers extension
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- A verification record of the extension: theorems proving `CRule.HoldsF rule d`
(`proofs`) or refuting it, `¬ CRule.HoldsF rule d` (`counterexamples`), per domain, as
`OSR.Calculus.CEntry` records them for v1.  A domain has at most one of the two. -/
structure Entry where
  rule : CRule
  ruleDecl : Lean.Name
  proofs : List (Domain × Lean.Name)
  counterexamples : List (Domain × Lean.Name) := []
  deriving Repr, Inhabited

/-- Whether the record lists each domain at most once, so no domain is both proved and
refuted. -/
def Entry.domainsDistinct (e : Entry) : Bool :=
  let ds := (e.proofs ++ e.counterexamples).map (·.1)
  ds.eraseDups.length == ds.length

end OSR.FractionalPower
