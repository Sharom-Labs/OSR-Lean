module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 4.7.6 #3 -/
def rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205647
  description := "RUBI 4.7.6 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:3" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#3"

/-- The heads `rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule003LinearPowerTimesSinPowerTimesCosPowerRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.6 #14 -/
def rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts : CalculusRule where
  id := "integration.rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m:14"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205658
  description := "Rubi 4.17.3.0 4.7.6 #14"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#14"

/-- The heads `rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule014LinearPowerTimesSecPowerTimesTanPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.6 #15 -/
def rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts : CalculusRule where
  id := "integration.rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m:15"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205659
  description := "Rubi 4.17.3.0 4.7.6 #15"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#15"

/-- The heads `rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule015LinearPowerTimesCscPowerTimesCotPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 4.7.6 #17 -/
def rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts : CalculusRule where
  id := "integration.rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m:17"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .int (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205661
  description := "Rubi 4.17.3.0 4.7.6 #17"
  provenance := releaseProvenance "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#17"

/-- The heads `rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule017LinearPowerTimesCscPowerTimesSecPowerByParts.heads : List HeadSemantics := []

/-- RUBI 4.7.6 #22 -/
def rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting : CalculusRule where
  id := "integration.rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))))]
  independent := ["e", "f", "m", "a", "b", "p", "c", "d", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 205669
  description := "RUBI 4.7.6 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:22" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#22"

/-- The heads `rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule025LinearPowerTimesTwoSinPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.6 #23 -/
def rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting : CalculusRule where
  id := "integration.rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))))]
  independent := ["e", "f", "m", "a", "b", "p", "c", "d", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .int (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 205670
  description := "RUBI 4.7.6 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:23" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#23"

/-- The heads `rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule026LinearPowerTimesTwoCosPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.6 #24 -/
def rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting : CalculusRule where
  id := "integration.rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))))]
  independent := ["e", "f", "m", "a", "b", "p", "c", "d", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 205671
  description := "RUBI 4.7.6 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:24" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#24"

/-- The heads `rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_07_06Rule027LinearPowerTimesSinPowerTimesCosPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 4.7.6 #26 -/
def rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts : CalculusRule where
  id := "integration.rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:26"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205673
  description := "RUBI 4.7.6 #26"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:26" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#26"

/-- The heads `rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi04_07_06UnreleasedRule026LinearPowerTimesSecPowerTimesTanPowerByParts.heads : List HeadSemantics := []

/-- RUBI 4.7.6 #27 -/
def rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts : CalculusRule where
  id := "integration.rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:27"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205674
  description := "RUBI 4.7.6 #27"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:27" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#27"

/-- The heads `rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi04_07_06UnreleasedRule027LinearPowerTimesCscPowerTimesCotPowerByParts.heads : List HeadSemantics := []

/-- RUBI 4.7.6 #28 -/
def rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts : CalculusRule where
  id := "integration.rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:28"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .int (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 205675
  description := "RUBI 4.7.6 #28"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:28" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#28"

/-- The heads `rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi04_07_06UnreleasedRule028LinearPowerTimesCscPowerTimesSecPowerByParts.heads : List HeadSemantics := []

end

end OSR.Rubi
