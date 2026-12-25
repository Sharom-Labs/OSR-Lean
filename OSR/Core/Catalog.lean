module

public import OSR.Core.Rule

@[expose] public section

/-!
# Entries of the rule catalogues
-/

namespace OSR

/-- A rule together with its proofs and migration findings. -/
structure CatalogEntry where
  rule : Rule
  /-- The declaration defining `rule`. -/
  ruleDecl : Lean.Name
  /-- Theorems proving `Rule.Holds rule d`, per domain. -/
  proofs : List (Domain × Lean.Name)
  /-- Domains attempted without a complete proof. -/
  unproved : List Domain := []
  /-- Migration findings (missing hypotheses, semantic gaps, …). -/
  findings : List String := []
  deriving Repr, Inhabited

end OSR
