module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.1 Sine normalization rules: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.1 #1 -/
def rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205436
  description := "RUBI 4.7.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:1" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#1"

/-- The heads `rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #2 -/
def rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205437
  description := "RUBI 4.7.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:2" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#2"

/-- The heads `rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #3 -/
def rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205438
  description := "RUBI 4.7.1 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:3" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#3"

/-- The heads `rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #4 -/
def rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.pow (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205439
  description := "RUBI 4.7.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:4" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#4"

/-- The heads `rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #5 -/
def rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205440
  description := "RUBI 4.7.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:5" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#5"

/-- The heads `rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #6 -/
def rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["c", "a", "b", "m", "d", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205441
  description := "RUBI 4.7.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:6" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#6"

/-- The heads `rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule006FunctionTimesSecPowerTimesCosPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #7 -/
def rubi04_07_01Rule007FunctionTimesTanPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule007FunctionTimesTanPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205442
  description := "RUBI 4.7.1 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:7" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#7"

/-- The heads `rubi04_07_01Rule007FunctionTimesTanPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule007FunctionTimesTanPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #8 -/
def rubi04_07_01Rule008FunctionTimesCotPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule008FunctionTimesCotPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := [.nint (.var "m"),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205443
  description := "RUBI 4.7.1 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:8" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#8"

/-- The heads `rubi04_07_01Rule008FunctionTimesCotPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule008FunctionTimesCotPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #9 -/
def rubi04_07_01Rule009FunctionTimesSecPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule009FunctionTimesSecPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := []
  priority := 205444
  description := "RUBI 4.7.1 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:9" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#9"

/-- The heads `rubi04_07_01Rule009FunctionTimesSecPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule009FunctionTimesSecPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #10 -/
def rubi04_07_01Rule010FunctionTimesCscPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule010FunctionTimesCscPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1)))))]
  independent := ["c", "a", "b", "m"]
  conditions := []
  priority := 205445
  description := "RUBI 4.7.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:10" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#10"

/-- The heads `rubi04_07_01Rule010FunctionTimesCscPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule010FunctionTimesCscPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #11 -/
def rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "a", "b", "n", "A", "B"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205446
  description := "RUBI 4.7.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:11" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#11"

/-- The heads `rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule011FunctionTimesSinPowerTimesLinearInCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #12 -/
def rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "a", "b", "n", "A", "B"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0)]
  priority := 205447
  description := "RUBI 4.7.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:12" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#12"

/-- The heads `rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule012FunctionTimesCosPowerTimesLinearInSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #13 -/
def rubi04_07_01Rule013FunctionTimesLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule013FunctionTimesLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205448
  description := "RUBI 4.7.1 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:13" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#13"

/-- The heads `rubi04_07_01Rule013FunctionTimesLinearInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule013FunctionTimesLinearInCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #14 -/
def rubi04_07_01Rule014FunctionTimesLinearInSecRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule014FunctionTimesLinearInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "B") (.app2 .mul (.var "A") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205449
  description := "RUBI 4.7.1 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:14" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#14"

/-- The heads `rubi04_07_01Rule014FunctionTimesLinearInSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule014FunctionTimesLinearInSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #15 -/
def rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "B", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205450
  description := "RUBI 4.7.1 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:15" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#15"

/-- The heads `rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule015FunctionTimesSinPowerTimesQuadraticInCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #16 -/
def rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "B", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205451
  description := "RUBI 4.7.1 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:16" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#16"

/-- The heads `rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule016FunctionTimesCosPowerTimesQuadraticInSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #17 -/
def rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205452
  description := "RUBI 4.7.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:17" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#17"

/-- The heads `rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule017FunctionTimesSinPowerTimesQuadraticBinomialInCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #18 -/
def rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.pow (.var "c") (.int 2)) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
  independent := ["c", "a", "b", "n", "A", "C"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205453
  description := "RUBI 4.7.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:18" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#18"

/-- The heads `rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule018FunctionTimesCosPowerTimesQuadraticBinomialInSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #19 -/
def rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205454
  description := "RUBI 4.7.1 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:19" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#19"

/-- The heads `rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule019FunctionTimesQuadraticInCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #20 -/
def rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "A") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205455
  description := "RUBI 4.7.1 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:20" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#20"

/-- The heads `rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule020FunctionTimesQuadraticInSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #21 -/
def rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "C", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205456
  description := "RUBI 4.7.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:21" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#21"

/-- The heads `rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule021FunctionTimesQuadraticBinomialInCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #22 -/
def rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "C") (.app2 .mul (.var "A") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2)) (.int (-1)))))]
  independent := ["A", "C", "a", "b"]
  conditions := [.ne (.var "A") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205457
  description := "RUBI 4.7.1 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:22" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#22"

/-- The heads `rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule022FunctionTimesQuadraticBinomialInSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #23 -/
def rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "A") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "B") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205458
  description := "RUBI 4.7.1 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:23" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#23"

/-- The heads `rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule023FunctionTimesLinearInSinAndCscRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #24 -/
def rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.var "C") (.app2 .mul (.var "A") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "B") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))]
  independent := ["A", "B", "a", "b", "C"]
  conditions := [.ne (.var "B") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0)]
  priority := 205459
  description := "RUBI 4.7.1 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:24" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#24"

/-- The heads `rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule024FunctionTimesLinearInCosAndSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #25 -/
def rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .mul (.var "B") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n1")))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n2")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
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
  priority := 205460
  description := "RUBI 4.7.1 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:25" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#25"

/-- The heads `rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule025FunctionTimesPowerSumInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.1 #26 -/
def rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting : CalculusRule where
  id := "integration.rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .mul (.var "B") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n1")))) (.app2 .mul (.var "C") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n2")))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))))))]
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
  priority := 205461
  description := "RUBI 4.7.1 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules:26" "4 Trig functions/4.7 Miscellaneous/4.7.1 Sine normalization rules.m#26"

/-- The heads `rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_01Rule026FunctionTimesPowerSumInCosRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
