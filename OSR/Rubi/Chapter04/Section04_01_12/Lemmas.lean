module

public import OSR.Toolkit.Provenance
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Section 4.1.12: the record of the source of older rules -/

namespace OSR.Rubi.Section04_01_12

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

end OSR.Rubi.Section04_01_12
