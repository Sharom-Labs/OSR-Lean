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

/-! # Rubi section 4.5.1.4: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.5.1.4, source ordinal 6. -/
def rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion : CalculusRule where
  id := "integration.rubi04_05_01_04Rule006CotPowerTimesLinearInCscExpansion"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:6"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.var "b") (.var "I2")))
  integrals := [("I1", (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m"))), ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := []
  priority := 4462
  description := "Rubi 4.17.3.0 4.5.1.4 #6"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:6", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

/-- Rubi 4.17.3.0, section 4.5.1.4, source ordinal 16. -/
def rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:16"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .add (.int (-1)) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0))]
  priority := 4472
  description := "Rubi 4.17.3.0 4.5.1.4 #16"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:16", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, section 4.5.1.4, source ordinal 10. -/
def rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:10"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 2) (.var "n"))) (.pow (.var "e") (.app2 .mul (.int (-2)) (.var "n")))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n")))) (.pow (.pow (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.var "n")), (.gt (.int 0) (.var "n")),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 4466
  description := "Rubi 4.17.3.0 4.5.1.4 #10"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:10", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_05_01_04Rule003CotPowerTimesLinearInCscReduction : CalculusRule where
  id := "integration.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.var "e") (.int (2))) (.pow (.var "m") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (2))))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  conditions := [.gt (.var "m") (.int (1)),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "m"]
  priority := 4459
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open Calculus

/-- RUBI 4.5.1.4, Toolkit.Statements.Helpers.integrationBounds_source rule 20 (OSR legacy ID). -/
def rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:20"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.powerExpression (.app1 .cot (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))) (Toolkit.variableExpression "m")) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b")
    (.app1 .csc (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))))) (Toolkit.variableExpression "n")))
  result := (Toolkit.variableExpression "osrIntegral1")
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.powerExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))) (Toolkit.variableExpression "m")) (Toolkit.powerExpression
    (Toolkit.sumExpression (Toolkit.variableExpression "b") (Toolkit.productExpression (Toolkit.variableExpression "a") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))))) (Toolkit.variableExpression "n"))) (Toolkit.powerExpression (Toolkit.powerExpression (.app1
    .sin (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))) (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.variableExpression "n"))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 0)), (Condition.int (Toolkit.variableExpression "n")),
    (Condition.int (Toolkit.variableExpression "m")), (.or (Condition.int (Toolkit.productExpression (Toolkit.variableExpression "m") (Toolkit.powerExpression (Toolkit.integerExpression 2) (Toolkit.integerExpression (-1))))) (.ge (Toolkit.integerExpression 1) (Toolkit.variableExpression "m")))]
  priority := 104367
  description := "RUBI 4.5.1.4, source rule 20 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromIntegrationRulesRevisionAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:20"
    "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#20" "4.16.1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.1.4 #3 -/
def rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy : CalculusRule where
  id := "integration.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.var "m") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13503
  description := "RUBI 4.5.1.4 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:3" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#3"

/-- RUBI 4.5.1.4 #12 -/
def rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansion : CalculusRule where
  id := "integration.rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansion"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13504
  description := "RUBI 4.5.1.4 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:12" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.5.1.4 #7 -/
def rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution : CalculusRule where
  id := "integration.rubi04_05_01_04Rule007CotPowerTimesPowerOfLinearInCscSubstitution"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int (-1)) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.var "x")) (.var "n"))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19669
  description := "RUBI 4.5.1.4 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:7" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#7"

end

section
open Calculus

/-- RUBI 4.5.1.4, Toolkit.Statements.Helpers.integrationRecovered_source rule 5 (OSR legacy ID). -/
def rubi04_05_01_04Rule005LinearInCscOverCotRewriting : CalculusRule where
  id := "integration.rubi04_05_01_04Rule005LinearInCscOverCotRewriting"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:5"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .csc (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))))) (Toolkit.powerExpression (.app1 .cot
    (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.variableExpression "osrIntegral1")
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "b") (Toolkit.productExpression (Toolkit.variableExpression "a") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression
    "x")))))) (Toolkit.powerExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d"]
  priority := 104352
  description := "RUBI 4.5.1.4, source rule 5 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:5"
    "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#5" "4.16.1"

/-- RUBI 4.5.1.4, Toolkit.Statements.Helpers.integrationRecovered_source rule 14 (OSR legacy ID). -/
def rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion : CalculusRule where
  id := "integration.rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:14"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "e") (.app1 .cot (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2))
    (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .csc (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b"))
    (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "e") (.app1 .cot (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression
    "x"))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "e") (.app1 .cot (Toolkit.sumExpression (Toolkit.variableExpression
    "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "b") (Toolkit.productExpression (Toolkit.variableExpression "a") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression
    "x"))))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.var "a") (.int 0)]
  priority := 104361
  description := "RUBI 4.5.1.4, source rule 14 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:14"
    "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#14" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.4 #1 -/
def rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution : CalculusRule where
  id := "integration.rubi04_05_01_04Rule001CotPowerTimesPowerOfLinearInCscSubstitution"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "b") (.var "n"))) (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.var "n")))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))))]
  substs := [("I1", (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205101
  description := "RUBI 4.5.1.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:1" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#1"

/-- RUBI 4.5.1.4 #2 -/
def rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution : CalculusRule where
  id := "integration.rubi04_05_01_04Rule002CotPowerTimesPowerOfLinearInCscSubstitution"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.var "n")))) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .nint (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205102
  description := "RUBI 4.5.1.4 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:2" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#2"

/-- RUBI 4.5.1.4 #4 -/
def rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction : CalculusRule where
  id := "integration.rubi04_05_01_04Rule004CotPowerTimesLinearInCscReduction"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))))]
  independent := ["e", "c", "d", "m", "a", "b"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205104
  description := "RUBI 4.5.1.4 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:4" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#4"

/-- RUBI 4.5.1.4 #8 -/
def rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated : CalculusRule where
  id := "integration.rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["e", "c", "d", "m", "a", "b", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 205108
  description := "RUBI 4.5.1.4 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:8" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#8"

/-- RUBI 4.5.1.4 #9 -/
def rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution : CalculusRule where
  id := "integration.rubi04_05_01_04Rule009CotPowerTimesPowerOfLinearInCscSubstitution"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.pow (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.var "n")) (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 2) (.app2 .mul (.var "a") (.pow (.var "x") (.int 2)))) (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.var "n")) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205109
  description := "RUBI 4.5.1.4 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:9" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#9"

/-- RUBI 4.5.1.4 #13 -/
def rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion : CalculusRule where
  id := "integration.rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "c", "d", "m", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 205113
  description := "RUBI 4.5.1.4 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:13" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#13"

/-- RUBI 4.5.1.4 #15 -/
def rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion : CalculusRule where
  id := "integration.rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["e", "c", "d", "m", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .gt (.int 0) (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))]
  priority := 205115
  description := "RUBI 4.5.1.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:15" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#15"

/-- RUBI 4.5.1.4 #17 -/
def rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.app2 .add (.int (-1)) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.int 0),
    .int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))]
  priority := 205117
  description := "RUBI 4.5.1.4 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:17" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#17"

/-- RUBI 4.5.1.4 #18 -/
def rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting : CalculusRule where
  id := "integration.rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.app2 .add (.int (-1)) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.int 2) (.int (-1)))))))]
  independent := ["c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .eq (.var "m") (.int (-2))]
  priority := 205118
  description := "RUBI 4.5.1.4 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:18" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#18"

/-- RUBI 4.5.1.4 #19 -/
def rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated : CalculusRule where
  id := "integration.rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["e", "c", "d", "m", "a", "b", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 205119
  description := "RUBI 4.5.1.4 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:19" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#19"

/-- RUBI 4.5.1.4 #21 -/
def rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated : CalculusRule where
  id := "integration.rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["e", "c", "d", "m", "a", "b", "n"]
  priority := 205121
  description := "RUBI 4.5.1.4 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:21" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#21"

/-- RUBI 4.5.1.4 #22 -/
def rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewriting : CalculusRule where
  id := "integration.rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")) (.pow (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "m")) (.int (-1)))))]
  independent := ["e", "c", "d", "m", "a", "b", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205122
  description := "RUBI 4.5.1.4 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:22" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#22"

/-- RUBI 4.5.1.4 #23 -/
def rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewriting : CalculusRule where
  id := "integration.rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewriting"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.var "m")) (.pow (.pow (.app2 .mul (.var "e") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "m") (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["e", "c", "d", "p", "m", "a", "b", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205123
  description := "RUBI 4.5.1.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:23" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#23"

/-- RUBI 4.5.1.4 #24 -/
def rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "p"))) (.var "m")) (.pow (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .mul (.var "m") (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))))]
  independent := ["e", "c", "d", "p", "m", "a", "b", "n"]
  conditions := [.nint (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 205124
  description := "RUBI 4.5.1.4 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:24" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#24"

end

end OSR.Rubi
