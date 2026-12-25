module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.1.1: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.1 #6, off a branch cut -/
def rubi04_05_01_01Rule007CscPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_05_01_01Rule007CscPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "b") (.int (-1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "b") (.int (-1)))) (.var "n")) (.int (-1)))))]
  independent := ["b", "c", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "b") (.int (-1))))]
  priority := 204993
  description := "RUBI 4.5.1.1 #6, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:6" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#6"

/-- The heads `rubi04_05_01_01Rule007CscPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_01Rule007CscPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
