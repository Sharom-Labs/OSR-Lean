module

public import OSR.Toolkit.Provenance
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Section 3.2: the record of the source of older rules -/

namespace OSR.Rubi.S3_2

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Helpers.migrated (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.Helpers.integrationRec98_repo, locator := legacy, revision := some Toolkit.Helpers.integrationRec98_rev, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

end OSR.Rubi.S3_2
