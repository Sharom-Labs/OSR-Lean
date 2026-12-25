module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.3 Secant normalization rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.3 #1 -/
def rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205481
  description := "RUBI 4.7.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:1" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#1"

/-- The heads `rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #2 -/
def rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205482
  description := "RUBI 4.7.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:2" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#2"

/-- The heads `rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #3 -/
def rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205483
  description := "RUBI 4.7.3 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:3" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#3"

/-- The heads `rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #4 -/
def rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205484
  description := "RUBI 4.7.3 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:4" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#4"

/-- The heads `rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #5 -/
def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205485
  description := "RUBI 4.7.3 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:5" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#5"

/-- The heads `rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #6 -/
def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205486
  description := "RUBI 4.7.3 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:6" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#6"

/-- The heads `rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #7 -/
def rubi04_07_03Rule007FunctionTimesSinPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule007FunctionTimesSinPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := []
  priority := 205487
  description := "RUBI 4.7.3 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:7" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#7"

/-- The heads `rubi04_07_03Rule007FunctionTimesSinPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule007FunctionTimesSinPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #8 -/
def rubi04_07_03Rule008FunctionTimesCosPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule008FunctionTimesCosPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := []
  priority := 205488
  description := "RUBI 4.7.3 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:8" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#8"

/-- The heads `rubi04_07_03Rule008FunctionTimesCosPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule008FunctionTimesCosPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #9 -/
def rubi04_07_03Rule009FunctionTimesTanPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule009FunctionTimesTanPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205489
  description := "RUBI 4.7.3 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:9" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#9"

/-- The heads `rubi04_07_03Rule009FunctionTimesTanPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule009FunctionTimesTanPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #10 -/
def rubi04_07_03Rule010FunctionTimesCotPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule010FunctionTimesCotPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205490
  description := "RUBI 4.7.3 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:10" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#10"

/-- The heads `rubi04_07_03Rule010FunctionTimesCotPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule010FunctionTimesCotPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #11 -/
def rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "a", "b", "n", "A", "B"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205491
  description := "RUBI 4.7.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:11" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#11"

/-- The heads `rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule011FunctionTimesSecPowerTimesLinearInCosRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #12 -/
def rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "a", "b", "n", "A", "B"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205492
  description := "RUBI 4.7.3 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:12" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#12"

/-- The heads `rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule012FunctionTimesCscPowerTimesLinearInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #13 -/
def rubi04_07_03Rule013FunctionTimesLinearInCosRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule013FunctionTimesLinearInCosRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205493
  description := "RUBI 4.7.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:13" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#13"

/-- The heads `rubi04_07_03Rule013FunctionTimesLinearInCosRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule013FunctionTimesLinearInCosRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #14 -/
def rubi04_07_03Rule014FunctionTimesLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule014FunctionTimesLinearInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205494
  description := "RUBI 4.7.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:14" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#14"

/-- The heads `rubi04_07_03Rule014FunctionTimesLinearInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule014FunctionTimesLinearInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #15 -/
def rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "B", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205495
  description := "RUBI 4.7.3 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:15" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#15"

/-- The heads `rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule015FunctionTimesSecPowerTimesQuadraticInCosRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #16 -/
def rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "B", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205496
  description := "RUBI 4.7.3 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:16" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#16"

/-- The heads `rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule016FunctionTimesCscPowerTimesQuadraticInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #17 -/
def rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205497
  description := "RUBI 4.7.3 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:17" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#17"

/-- The heads `rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule017FunctionTimesSecPowerTimesQuadraticBinomialInCosRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #18 -/
def rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205498
  description := "RUBI 4.7.3 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:18" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#18"

/-- The heads `rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule018FunctionTimesCscPowerTimesQuadraticBinomialInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #19 -/
def rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205499
  description := "RUBI 4.7.3 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:19" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#19"

/-- The heads `rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule019FunctionTimesQuadraticInCosRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #20 -/
def rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205500
  description := "RUBI 4.7.3 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:20" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#20"

/-- The heads `rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule020FunctionTimesQuadraticInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #21 -/
def rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "C", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205501
  description := "RUBI 4.7.3 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:21" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#21"

/-- The heads `rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule021FunctionTimesQuadraticBinomialInCosRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #22 -/
def rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "C", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0)]
  excluded := [(.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  priority := 205502
  description := "RUBI 4.7.3 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:22" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#22"

/-- The heads `rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule022FunctionTimesQuadraticBinomialInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #23 -/
def rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .mul (.var "B") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n1")))) (.app2 .mul (.var "C") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n2")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["A", "a", "b", "n", "B", "n1", "C", "n2"]
  conditions := [.eq (.var "n1") (.app2 .add (.var "n") (.int 1)),
    .eq (.var "n2") (.app2 .add (.var "n") (.int 2)),
    .ne (.var "A") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n1") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "n2") (.int 0)]
  priority := 205503
  description := "RUBI 4.7.3 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:23" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#23"

/-- The heads `rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule023FunctionTimesPowerSumInSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.3 #24 -/
def rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting : CalculusRule where
  id := "integration.rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .mul (.var "B") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n1")))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n2")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["A", "a", "b", "n", "B", "n1", "C", "n2"]
  conditions := [.eq (.var "n1") (.app2 .add (.var "n") (.int 1)),
    .eq (.var "n2") (.app2 .add (.var "n") (.int 2)),
    .ne (.var "A") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "n1") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "n2") (.int 0)]
  priority := 205504
  description := "RUBI 4.7.3 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules:24" "4 Trig functions/4.7 Miscellaneous/4.7.3 Secant normalization rules.m#24"

/-- The heads `rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_03Rule024FunctionTimesPowerSumInCscRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
