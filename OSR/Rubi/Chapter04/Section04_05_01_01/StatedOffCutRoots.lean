module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.1.1: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.1 #5, off a branch cut -/
def rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")) (.int (-1)))))]
  independent := ["b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  priority := 204992
  description := "RUBI 4.5.1.1 #5, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:5" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#5"

/-- The heads `rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_01Rule006CscPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
