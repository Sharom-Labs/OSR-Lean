module

public import OSR.Core.Calculus
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Basic
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.10: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_05_10Rule009LinearPowerTimesCscPowerReduction : CalculusRule where
  id := "integration.rubi04_05_10Rule009LinearPowerTimesCscPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.var "n") (.int (2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int (1))) (.pow (.app2 .mul (.pow (.var "b") (.int (2))) (.var "n")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int (2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.pow (.var "f") (.int (2))) (.pow (.var "n") (.int (2)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int (2)))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  conditions := [.gt (.int (-1)) (.var "n"), .gt (.var "m") (.int (1)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  priority := 4766
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.10 #8 -/
def rubi04_05_10Rule008LinearTimesCscPowerReduction : CalculusRule where
  id := "integration.rubi04_05_10Rule008LinearTimesCscPowerReduction"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["b", "c", "d", "e", "f", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13351
  description := "RUBI 4.5.10 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:8" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#8"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.10 #9 -/
def rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy : CalculusRule where
  id := "integration.rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopy"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.var "n")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13506
  description := "RUBI 4.5.10 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:9" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#9"

/-- RUBI 4.5.10 #7 -/
def rubi04_05_10Rule007LinearPowerTimesCscPowerReduction : CalculusRule where
  id := "integration.rubi04_05_10Rule007LinearPowerTimesCscPowerReduction"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .gt (.var "m") (.int 1),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13557
  description := "RUBI 4.5.10 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:7" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#7"

/-- RUBI 4.5.10 #5 -/
def rubi04_05_10Rule005LinearPowerTimesCscSquaredReduction : CalculusRule where
  id := "integration.rubi04_05_10Rule005LinearPowerTimesCscSquaredReduction"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["c", "d", "e", "f", "m"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13605
  description := "RUBI 4.5.10 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:5" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.10 #6 -/
def rubi04_05_10Rule006LinearTimesCscPowerReduction : CalculusRule where
  id := "integration.rubi04_05_10Rule006LinearTimesCscPowerReduction"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.var "n") (.int 2),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13752
  description := "RUBI 4.5.10 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:6" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#6"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.10 #10 -/
def rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting : CalculusRule where
  id := "integration.rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.int (-1)))))]
  independent := ["c", "d", "m", "b", "e", "f", "n"]
  conditions := [.nint (.var "n")]
  priority := 205411
  description := "RUBI 4.5.10 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:10" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#10"

/-- RUBI 4.5.10 #11 -/
def rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated : CalculusRule where
  id := "integration.rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "e", "f", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 205412
  description := "RUBI 4.5.10 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:11" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#11"

/-- RUBI 4.5.10 #12 -/
def rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.int (-1)) (.var "n"))) (.int (-1))))))]
  independent := ["c", "d", "m", "a", "b", "e", "f", "n"]
  conditions := [.int (.var "n"),
    .gt (.int 0) (.var "n"),
    .int (.var "m"),
    .gt (.var "m") (.int 0)]
  priority := 205413
  description := "RUBI 4.5.10 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:12" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#12"

/-- RUBI 4.5.10 #14 -/
def rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated : CalculusRule where
  id := "integration.rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "e", "f", "n"]
  priority := 205415
  description := "RUBI 4.5.10 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:14" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#14"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.10 #15 -/
def rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluated : CalculusRule where
  id := "integration.rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluated"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 205416
  description := "RUBI 4.5.10 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:15" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#15"

/-- RUBI 4.5.10 #16 -/
def rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluated : CalculusRule where
  id := "integration.rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluated"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 205417
  description := "RUBI 4.5.10 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n:16" "4 Trig functions/4.5 Secant/4.5.10 (c+d x)^m (a+b sec)^n.m#16"

end

end OSR.Rubi
