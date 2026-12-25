module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.0.2: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.2 #11, off a branch cut -/
def rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.var "n"))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 203805
  description := "RUBI 4.1.0.2 #11, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:11" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#11"

/-- The heads `rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.0.2 #12, off a branch cut -/
def rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.var "n"))) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 203806
  description := "RUBI 4.1.0.2 #12, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:12" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#12"

/-- The heads `rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.0.2 #13, off a branch cut -/
def rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.pow (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))) (.var "m")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1))))]
  priority := 203807
  description := "RUBI 4.1.0.2 #13, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:13" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#13"

/-- The heads `rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_02Rule015CosPowerTimesTanPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.0.2 #14, off a branch cut -/
def rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 203808
  description := "RUBI 4.1.0.2 #14, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:14" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#14"

/-- The heads `rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_02Rule016CotPowerTimesTanPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.1.0.2 #28, off a branch cut -/
def rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:28"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.pow (.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1)))) (.var "m")) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .mul (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "a") (.int (-1))))]
  priority := 203822
  description := "RUBI 4.1.0.2 #28, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:28" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#28"

/-- The heads `rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_02Rule031CscPowerTimesTanPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
