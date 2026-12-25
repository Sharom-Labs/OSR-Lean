module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 6.7.6 #3 -/
def rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting : CalculusRule where
  id := "integration.rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 206768
  description := "RUBI 6.7.6 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:3" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#3"

/-- The heads `rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule003LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 6.7.6 #14 -/
def rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts : CalculusRule where
  id := "integration.rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m:14"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206779
  description := "Rubi 4.17.3.0 6.7.6 #14"
  provenance := releaseProvenance "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#14"

/-- The heads `rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule014LinearPowerTimesSechPowerTimesTanhPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 6.7.6 #15 -/
def rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts : CalculusRule where
  id := "integration.rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m:15"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206780
  description := "Rubi 4.17.3.0 6.7.6 #15"
  provenance := releaseProvenance "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#15"

/-- The heads `rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule015LinearPowerTimesCschPowerTimesCothPowerByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 6.7.6 #17 -/
def rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts : CalculusRule where
  id := "integration.rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m:17"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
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
  priority := 206782
  description := "Rubi 4.17.3.0 6.7.6 #17"
  provenance := releaseProvenance "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#17"

/-- The heads `rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule017LinearPowerTimesCschPowerTimesSechPowerByParts.heads : List HeadSemantics := []

/-- RUBI 6.7.6 #22 -/
def rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting : CalculusRule where
  id := "integration.rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))))]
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
  priority := 206790
  description := "RUBI 6.7.6 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:22" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#22"

/-- The heads `rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule025LinearPowerTimesTwoSinhPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.6 #23 -/
def rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting : CalculusRule where
  id := "integration.rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .cosh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))))]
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
  priority := 206791
  description := "RUBI 6.7.6 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:23" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#23"

/-- The heads `rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule026LinearPowerTimesTwoCoshPowersRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.6 #24 -/
def rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting : CalculusRule where
  id := "integration.rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p"))) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .sinh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")) (.pow (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "q")))))]
  independent := ["e", "f", "m", "a", "b", "p", "c", "d", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 206792
  description := "RUBI 6.7.6 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:24" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#24"

/-- The heads `rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting` uses, with their registered meanings. -/
noncomputable def rubi06_07_06Rule027LinearPowerTimesSinhPowerTimesCoshPowerRewriting.heads : List HeadSemantics := []

/-- RUBI 6.7.6 #26 -/
def rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts : CalculusRule where
  id := "integration.rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:26"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .tanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206794
  description := "RUBI 6.7.6 #26"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:26" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#26"

/-- The heads `rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi06_07_06UnreleasedRule026LinearPowerTimesSechPowerTimesTanhPowerByParts.heads : List HeadSemantics := []

/-- RUBI 6.7.6 #27 -/
def rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts : CalculusRule where
  id := "integration.rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:27"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .coth (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.var "I1")))]
  independent := ["c", "d", "m", "a", "b", "n", "p"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 206795
  description := "RUBI 6.7.6 #27"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:27" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#27"

/-- The heads `rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi06_07_06UnreleasedRule027LinearPowerTimesCschPowerTimesCothPowerByParts.heads : List HeadSemantics := []

/-- RUBI 6.7.6 #28 -/
def rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts : CalculusRule where
  id := "integration.rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:28"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .csch (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")) (.pow (.app1 .sech (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))),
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
  priority := 206796
  description := "RUBI 6.7.6 #28"
  provenance := migratedListProvenance "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:28" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#28"

/-- The heads `rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts` uses, with their registered meanings. -/
noncomputable def rubi06_07_06UnreleasedRule028LinearPowerTimesCschPowerTimesSechPowerByParts.heads : List HeadSemantics := []

end

end OSR.Rubi
