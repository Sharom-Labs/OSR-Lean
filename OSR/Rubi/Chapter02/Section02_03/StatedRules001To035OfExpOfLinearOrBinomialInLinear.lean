module

public import OSR.HeadSemantics
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi02_03Rule012ExpOfBinomialInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule012ExpOfBinomialInLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app1 .ln (.var "F"))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  conditions := [.int (.app2 .mul (.int (2)) (.pow (.var "n") (.int (-1)))), .int (.var "n"), .gt (.int (0)) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "n"]
  priority := 2695
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:27"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.var "f") (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "b")) (.pow (.var "d") (.int (2)))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2)))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (2)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (2))))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (0)), .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  priority := 2710
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#27", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:28"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (0)), .int (.var "n"), .gt (.var "n") (.int (2)), .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m", "n"]
  priority := 2711
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#28", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #13 -/
def rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule015LinearPowerTimesExpOfBinomialInLinearClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 5490
  description := "RUBI 2.3 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:13" "2 Exponentials/2.3 Miscellaneous exponentials.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #11 -/
def rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy : CalculusRule where
  id := "integration.rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:11"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .ln (.var "F"))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "c", "d", "n"]
  conditions := [.int (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 910
  description := "RUBI 2.3 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:11" "2 Exponentials/2.3 Miscellaneous exponentials.m#11"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #24 -/
def rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy : CalculusRule where
  id := "integration.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 2),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 1660
  description := "RUBI 2.3 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24" "2 Exponentials/2.3 Miscellaneous exponentials.m#24"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #23 -/
def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy : CalculusRule where
  id := "integration.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.var "d") (.int 2))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 2200
  description := "RUBI 2.3 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23" "2 Exponentials/2.3 Miscellaneous exponentials.m#23"

/-- RUBI 2.3 #26 -/
def rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 2210
  description := "RUBI 2.3 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26" "2 Exponentials/2.3 Miscellaneous exponentials.m#26"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #8 -/
def rubi02_03Rule009ExpClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule009ExpClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:8"
  shape := .antideriv; x := "x"
  body := (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203319
  description := "RUBI 2.3 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:8" "2 Exponentials/2.3 Miscellaneous exponentials.m#8"

/-- RUBI 2.3 #15 -/
def rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule017LinearPowerTimesExpOfBinomialInLinearSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:15"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.eq (.var "n") (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int (-1))]
  priority := 203327
  description := "RUBI 2.3 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:15" "2 Exponentials/2.3 Miscellaneous exponentials.m#15"

/-- RUBI 2.3 #16 -/
def rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203328
  description := "RUBI 2.3 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:16" "2 Exponentials/2.3 Miscellaneous exponentials.m#16"

/-- RUBI 2.3 #18 -/
def rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n"))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["c", "d", "m", "F", "a", "b", "n"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "m") (.int (-1)),
    .defined (.app1 .ln (.var "F"))]
  priority := 203330
  description := "RUBI 2.3 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:18" "2 Exponentials/2.3 Miscellaneous exponentials.m#18"

/-- The heads `rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule020LinearPowerTimesExpOfBinomialInLinearReduction.heads : List HeadSemantics := []

/-- RUBI 2.3 #22 -/
def rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "d") (.int 2))) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "f") (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "d") (.int 2))) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))))]
  independent := ["e", "f", "m", "F", "a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .rat (.var "m"),
    .nint (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203336
  description := "RUBI 2.3 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:22" "2 Exponentials/2.3 Miscellaneous exponentials.m#22"

/-- RUBI 2.3 #25 -/
def rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion : CalculusRule where
  id := "integration.rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "f") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203339
  description := "RUBI 2.3 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:25" "2 Exponentials/2.3 Miscellaneous exponentials.m#25"

/-- RUBI 2.3 #27 -/
def rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "n", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)]
  priority := 203341
  description := "RUBI 2.3 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:27" "2 Exponentials/2.3 Miscellaneous exponentials.m#27"

/-- RUBI 2.3 #31 -/
def rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "h")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "b")) (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int (-1)))))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0)]
  priority := 203345
  description := "RUBI 2.3 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:31" "2 Exponentials/2.3 Miscellaneous exponentials.m#31"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 2.3 #1 -/
def rubi02_03Rule001ExpPowerClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule001ExpPowerClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:1"
  shape := .antideriv; x := "x"
  body := (.pow (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n"))
  result := (.app2 .mul (.pow (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.var "n") (.app1 .ln (.var "F"))) (.var "v1")) (.int (-1))))
  independent := ["F", "v0", "v1", "n"]
  conditions := [.ne (.var "v1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203311
  description := "Rubi 4.17.3.0 2.3 #1"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#1"

/-- Rubi 4.17.3.0 2.3 #4 -/
def rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule004LinearPowerTimesLinearTimesExpClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["d", "e", "m", "f", "g", "F", "v0", "v1"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "v1")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.app1 .ln (.var "F")))) (.int 0),
    .ne (.var "v1") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203314
  description := "Rubi 4.17.3.0 2.3 #4"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#4"

/-- Rubi 4.17.3.0 2.3 #7 -/
def rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:7"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app1 .ln (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1))))
  independent := ["F", "v0", "v1", "d", "n", "e", "h", "f", "g"]
  conditions := [.eq (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))),
    .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))),
    .ne (.var "n") (.int (-1)),
    .ne (.var "v1") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.var "x"))]
  priority := 203317
  description := "Rubi 4.17.3.0 2.3 #7"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#7"

/-- The heads `rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule007ExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 2.3 #8 -/
def rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app1 .ln (.app2 .mul (.var "d") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.pow (.app1 .ln (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "n") (.int 1)) (.int (-1))))
  independent := ["m", "F", "v0", "v1", "d", "n", "e", "h", "f", "g"]
  conditions := [.eq (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.app2 .add (.var "n") (.int 1))),
    .eq (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "v1") (.var "e")) (.app1 .ln (.var "F"))),
    .ne (.var "n") (.int (-1)),
    .ne (.var "v1") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "d") (.var "x"))]
  priority := 203318
  description := "Rubi 4.17.3.0 2.3 #8"
  provenance := releaseProvenance "2 Exponentials/2.3 Miscellaneous exponentials.m#8"

/-- The heads `rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule008XPowerTimesExpTimesLogPowerTimesLinearInProductOfLinearAndLogClosedForm.heads : List HeadSemantics := []

end

end OSR.Rubi
