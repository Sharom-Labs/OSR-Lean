module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.1.2: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.2 #37, off a branch cut -/
def rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.app2 .mul (.int 2) (.fn "k" (.args [(.var "p")])))) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.app2 .mul (.var "g") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.int (-1)))))]
  independent := ["g", "e", "f", "p", "a", "b", "m"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 203908
  description := "RUBI 4.1.1.2 #37, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:37" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#37"

/-- The heads `rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_02Rule039SecPowerTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
