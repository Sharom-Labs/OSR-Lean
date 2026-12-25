module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.7.2: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.2 #1, off a branch cut -/
def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205462
  description := "RUBI 4.7.2 #1, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:1" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#1"

/-- The heads `rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #2, off a branch cut -/
def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205463
  description := "RUBI 4.7.2 #2, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:2" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#2"

/-- The heads `rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #3, off a branch cut -/
def rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205464
  description := "RUBI 4.7.2 #3, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:3" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#3"

/-- The heads `rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule003FunctionTimesCotPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.2 #4, off a branch cut -/
def rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205465
  description := "RUBI 4.7.2 #4, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules:4" "4 Trig functions/4.7 Miscellaneous/4.7.2 Tangent normalization rules.m#4"

/-- The heads `rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_02Rule004FunctionTimesTanPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
