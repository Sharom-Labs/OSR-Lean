module

public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Where the rules of this section come from. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def Section04_01_12.rubiSourceSection : String := "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p"

def Section04_01_12.rubiSourceFile : String := "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section04_01_12.provenanceFromIntegrationRulesAndRubiInSection040112 (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

end OSR.Rubi
