module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.7.3: forms for ℂ off the branch cuts of a factor taken out of the integral -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.3 #1, off a branch cut -/
def rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205481
  description := "RUBI 4.7.3 #1, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:1" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#1"

/-- The heads `rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #2, off a branch cut -/
def rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205482
  description := "RUBI 4.7.3 #2, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:2" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#2"

/-- The heads `rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #3, off a branch cut -/
def rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205483
  description := "RUBI 4.7.3 #3, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:3" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#3"

/-- The heads `rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #4, off a branch cut -/
def rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205484
  description := "RUBI 4.7.3 #4, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:4" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#4"

/-- The heads `rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #5, off a branch cut -/
def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205485
  description := "RUBI 4.7.3 #5, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:5" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#5"

/-- The heads `rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #6, off a branch cut -/
def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))),
    (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205486
  description := "RUBI 4.7.3 #6, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:6" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#6"

/-- The heads `rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #7, off a branch cut -/
def rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205487
  description := "RUBI 4.7.3 #7, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:7" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#7"

/-- The heads `rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule007FunctionTimesSinPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #8, off a branch cut -/
def rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
  priority := 205488
  description := "RUBI 4.7.3 #8, off a branch cut"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:8" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#8"

/-- The heads `rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule008FunctionTimesCosPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
