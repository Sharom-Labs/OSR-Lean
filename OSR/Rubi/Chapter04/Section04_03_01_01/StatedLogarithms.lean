module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.3.1.1: logarithms with an absolute value for ℝ, and off the branch cut for ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.1.1 #3, for both signs of the argument of the logarithm -/
def rubi04_03_01_01Rule003TanClosedFormAbsoluteValueForm : CalculusRule where
  id := "integration.rubi04_03_01_01Rule003TanClosedFormAbsoluteValueForm"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:3"
  shape := .antideriv; x := "x"
  body := (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "c"), (.var "d")])) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.fn "k" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 204683
  description := "RUBI 4.3.1.1 #3, for both signs of the argument of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:3" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#3"

/-- The heads `rubi04_03_01_01Rule003TanClosedFormAbsoluteValueForm` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_01Rule003TanClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- RUBI 4.3.1.1 #3, off the branch cut of the logarithm -/
def rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:3"
  shape := .antideriv; x := "x"
  body := (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "c"), (.var "d")])) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.fn "k" (.args [(.var "c"), (.var "d")])) (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "c"), (.var "d")])) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  priority := 204683
  description := "RUBI 4.3.1.1 #3, off the branch cut of the logarithm"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:3" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#3"

/-- The heads `rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_01Rule003TanClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
