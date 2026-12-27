module

public import OSR.Core.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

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

def rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction : CalculusRule where
  id := "integration.rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:44"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.var "e") (.int (2)))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d"))) (.int (0)), .gt (.var "m") (.int (1)),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "m"]
  priority := 2727
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#44", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction : CalculusRule where
  id := "integration.rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:46"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "e") (.int (2))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int (2)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int (2))))))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (2))) (.var "c")) (.var "d"))) (.int (0)), .gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  independent := ["F", "a", "b", "c", "d", "e", "m"]
  priority := 2729
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#46", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting : CalculusRule where
  id := "integration.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "b")) (.pow (.var "d") (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3620
  description := "RUBI 2.3 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32" "2 Exponentials/2.3 Miscellaneous exponentials.m#32"

def rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting : CalculusRule where
  id := "integration.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "b") (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3630
  description := "RUBI 2.3 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33" "2 Exponentials/2.3 Miscellaneous exponentials.m#33"

def rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm : CalculusRule where
  id := "integration.rubi02_03Rule043LinearTimesExpOfQuadraticClosedForm"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:39"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1))))
  independent := ["F", "a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3640
  description := "RUBI 2.3 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:39" "2 Exponentials/2.3 Miscellaneous exponentials.m#39"

def rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy : CalculusRule where
  id := "integration.rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "e") (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3650
  description := "RUBI 2.3 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:40" "2 Exponentials/2.3 Miscellaneous exponentials.m#40"

def rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy : CalculusRule where
  id := "integration.rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:42"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 3660
  description := "RUBI 2.3 #42"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:42" "2 Exponentials/2.3 Miscellaneous exponentials.m#42"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #37 -/
def rubi02_03Rule041ExpOfQuadraticRewriting : CalculusRule where
  id := "integration.rubi02_03Rule041ExpOfQuadraticRewriting"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.var "F") (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["F", "a", "b", "c"]
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 5500
  description := "RUBI 2.3 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37" "2 Exponentials/2.3 Miscellaneous exponentials.m#37"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 2.3 #35 -/
def rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction : CalculusRule where
  id := "integration.rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 2220
  description := "RUBI 2.3 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35" "2 Exponentials/2.3 Miscellaneous exponentials.m#35"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #34 -/
def rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion : CalculusRule where
  id := "integration.rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "h") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h")))) (.pow (.var "h") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.int (-1)))))]
  independent := ["F", "e", "f", "a", "b", "c", "d", "g", "h"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203348
  description := "RUBI 2.3 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:34" "2 Exponentials/2.3 Miscellaneous exponentials.m#34"

/-- RUBI 2.3 #36 -/
def rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution : CalculusRule where
  id := "integration.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:36"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "h") (.app2 .add (.app2 .mul (.var "d") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "j")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "F") (.app2 .add (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "j")))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "j"))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "f")) (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "j"))) (.int (-1)))))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["F", "e", "f", "a", "b", "c", "d", "g", "h", "i", "j"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "j"))) (.int 0)]
  priority := 203350
  description := "RUBI 2.3 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:36" "2 Exponentials/2.3 Miscellaneous exponentials.m#36"

/-- RUBI 2.3 #43 -/
def rubi02_03Rule047LinearTimesExpOfQuadraticReduction : CalculusRule where
  id := "integration.rubi02_03Rule047LinearTimesExpOfQuadraticReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))]
  independent := ["d", "e", "F", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203357
  description := "RUBI 2.3 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:43" "2 Exponentials/2.3 Miscellaneous exponentials.m#43"

/-- RUBI 2.3 #44 -/
def rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction : CalculusRule where
  id := "integration.rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "e") (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["d", "e", "m", "F", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203358
  description := "RUBI 2.3 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:44" "2 Exponentials/2.3 Miscellaneous exponentials.m#44"

/-- RUBI 2.3 #45 -/
def rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction : CalculusRule where
  id := "integration.rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["d", "e", "m", "F", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1)]
  priority := 203359
  description := "RUBI 2.3 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:45" "2 Exponentials/2.3 Miscellaneous exponentials.m#45"

/-- RUBI 2.3 #46 -/
def rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))]
  independent := ["d", "e", "m", "F", "a", "b", "c"]
  priority := 203360
  description := "RUBI 2.3 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:46" "2 Exponentials/2.3 Miscellaneous exponentials.m#46"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #38 -/
def rubi02_03Rule042ExpOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule042ExpOfQuadraticUnevaluated"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:38"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))))
  result := (.var "I1")
  integrals := [("I1", (.pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))))]
  independent := ["F", "v0", "v1", "v2"]
  conditions := [.ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203352
  description := "RUBI 2.3 #38"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:38" "2 Exponentials/2.3 Miscellaneous exponentials.m#38"

/-- RUBI 2.3 #47 -/
def rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.var "v2") (.pow (.var "x") (.int 2)))))))]
  independent := ["u0", "u1", "m", "F", "v0", "v1", "v2"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v2") (.int 0),
    .or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 0))]
  priority := 203361
  description := "RUBI 2.3 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:47" "2 Exponentials/2.3 Miscellaneous exponentials.m#47"

end

end OSR.Rubi
