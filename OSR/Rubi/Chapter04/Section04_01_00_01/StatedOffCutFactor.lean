module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.0.1: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.1 #21, off a branch cut -/
def rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 203789
  description := "RUBI 4.1.0.1 #21, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:21" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#21"

/-- The heads `rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.0.1 #22, off a branch cut -/
def rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 203790
  description := "RUBI 4.1.0.1 #22, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:22" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#22"

/-- The heads `rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_01Rule028SinPowerTimesSecPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.0.1 #23, off a branch cut -/
def rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 203791
  description := "RUBI 4.1.0.1 #23, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:23" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#23"

/-- The heads `rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_01Rule029SinPowerTimesSecPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.0.1 #24, off a branch cut -/
def rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.var "b")) (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 203792
  description := "RUBI 4.1.0.1 #24, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:24" "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#24"

/-- The heads `rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
