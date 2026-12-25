module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.3.1.1 (a+b tan)^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.3.1.1 #3 -/
def rubi04_03_01_01Rule003TanClosedForm : CalculusRule where
  id := "integration.rubi04_03_01_01Rule003TanClosedForm"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:3"
  shape := .antideriv; x := "x"
  body := (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "c"), (.var "d")])) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.fn "k" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204683
  description := "RUBI 4.3.1.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:3" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#3"

/-- The heads `rubi04_03_01_01Rule003TanClosedForm` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_01Rule003TanClosedForm.heads : List HeadSemantics := []

end

end OSR.Rubi
