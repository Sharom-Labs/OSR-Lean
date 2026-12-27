module

public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Core.Calculus

@[expose] public section

/-! # Shared definitions of the mechanically stated RUBI rules

Provenance helpers for `OSR/Rubi/Stated/Section*.lean`, written by
`scripts/state_rubi_rules.py`. -/

namespace OSR.Rubi.Stated.Common

open OSR OSR.Calculus

export OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- The OpenSymbolicRules/Integration commit the vendored rule lists come from. -/
def ruleListRevision : String := "cdbe5b767c3c3eb44bd3e1ad1c7499007406ead5"

/-- Provenance of a rule of the list numbered by the conversion (a rule later
than Rubi 4.16.1). -/
def migratedListProvenance (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some ruleListRevision,
        license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.17.3.0", license := some "MIT" }] }

/-- Provenance of a rule of the Rubi 4.17.3.0 release. -/
def releaseProvenance (rubi : String) : Provenance :=
  { method := .derived,
    sources := [{ name := "Rubi", locator := rubi, revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end OSR.Rubi.Stated.Common
