module

public import OSR.Heads.CosIntegral
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.12: CosIntegral, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.12 #24, off the branch cut of the special function -/
def rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .cos (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1))))
  independent := ["d", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))]
  priority := 204584
  description := "RUBI 4.1.12 #24, off the branch cut of the special function"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:24" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#24"

/-- The heads `rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_12Rule026CosOfXPowerOverXClosedFormAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.cosIntegral]

end OSR.Rubi
