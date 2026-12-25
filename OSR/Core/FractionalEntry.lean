module

public import OSR.Core.Calculus

@[expose] public section

/-!
# Verification records of the fractional powers extension
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- A verification record of the extension: theorems proving `CalculusRule.HoldsF rule d`
(`proofs`) or refuting it, `¬ CalculusRule.HoldsForAllExponents rule d` (`counterexamples`), per domain, as
`OSR.Calculus.CalculusCatalogEntry` records them for v1.  A domain has at most one of the two. -/
structure ExportEntry where
  rule : CalculusRule
  ruleDecl : Lean.Name
  proofs : List (Domain × Lean.Name)
  counterexamples : List (Domain × Lean.Name) := []
  deriving Repr, Inhabited

/-- Whether the record lists each domain at most once, so no domain is both proved and
refuted. -/
def ExportEntry.domainsDistinct (e : ExportEntry) : Bool :=
  let ds := (e.proofs ++ e.counterexamples).map (·.1)
  ds.eraseDups.length == ds.length

end OSR.FractionalPower
