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

/-! # Rubi section 4.3.10: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_03_10Rule005LinearPowerTimesTanPowerReduction : CalculusRule where
  id := "integration.rubi04_03_10Rule005LinearPowerTimesTanPowerReduction"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m:5"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.var "b") (.int (2))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (2)))))))]
  conditions := [.gt (.var "n") (.int (1)), .gt (.var "m") (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  priority := 4293
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.3.10 #17 -/
def rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction : CalculusRule where
  id := "integration.rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "f")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12687
  description := "RUBI 4.3.10 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:17" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.3.10 #5 -/
def rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy : CalculusRule where
  id := "integration.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12918
  description := "RUBI 4.3.10 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:5" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#5"

end

section
open Calculus

/-- RUBI 4.3.10, Toolkit.Statements.Helpers.integrationRecovered_source rule 9 (OSR legacy ID). -/
def rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction : CalculusRule where
  id := "integration.rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:9"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b")
    (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))) (Toolkit.sumExpression (Toolkit.variableExpression "a")
    (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.variableExpression
    "b") (Toolkit.variableExpression "d")) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "f")) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "d"))
    (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "e")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "f")) (Toolkit.variableExpression "x"))))
    (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression
    "e")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "f")) (Toolkit.variableExpression "x")))) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [(.eq (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2))) (Toolkit.integerExpression 0))]
  priority := 104189
  description := "RUBI 4.3.10, source rule 9 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:9"
    "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#9" "4.16.1"

/-- RUBI 4.3.10, Toolkit.Statements.Helpers.integrationRecovered_source rule 11 (OSR legacy ID). -/
def rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction : CalculusRule where
  id := "integration.rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:11"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))) (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .tan (Toolkit.sumExpression
    (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.productExpression (.app1 .ln (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.variableExpression
    "d")) (Toolkit.integerExpression (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "a")) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1)
    (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "b")) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "e")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "f")) (Toolkit.variableExpression "x"))))
    (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression
    "e")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "f")) (Toolkit.variableExpression "x")))) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [(.eq (Toolkit.sumExpression (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.variableExpression "b") (Toolkit.integerExpression 2))) (Toolkit.integerExpression 0))]
  priority := 104191
  description := "RUBI 4.3.10, source rule 11 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:11"
    "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#11" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.10 #6 -/
def rubi04_03_10Rule006LinearPowerTimesTanPowerReduction : CalculusRule where
  id := "integration.rubi04_03_10Rule006LinearPowerTimesTanPowerReduction"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["c", "d", "m", "b", "e", "f", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204937
  description := "RUBI 4.3.10 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:6" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#6"

/-- RUBI 4.3.10 #7 -/
def rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated : CalculusRule where
  id := "integration.rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "e", "f", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0)]
  priority := 204938
  description := "RUBI 4.3.10 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:7" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#7"

/-- RUBI 4.3.10 #8 -/
def rubi04_03_10Rule008LinearPowerOverLinearInTanReduction : CalculusRule where
  id := "integration.rubi04_03_10Rule008LinearPowerOverLinearInTanReduction"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "f")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "f")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b", "e", "f"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204939
  description := "RUBI 4.3.10 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:8" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#8"

/-- RUBI 4.3.10 #10 -/
def rubi04_03_10Rule010LinearPowerOverLinearInTanReduction : CalculusRule where
  id := "integration.rubi04_03_10Rule010LinearPowerOverLinearInTanReduction"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int 2))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "f")) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["c", "d", "m", "a", "b", "e", "f"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "m") (.int (-2)),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204941
  description := "RUBI 4.3.10 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:10" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#10"

/-- RUBI 4.3.10 #12 -/
def rubi04_03_10Rule013LinearPowerOverLinearInTanReduction : CalculusRule where
  id := "integration.rubi04_03_10Rule013LinearPowerOverLinearInTanReduction"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))]
  independent := ["c", "d", "m", "a", "b", "e", "f"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .nint (.var "m"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204943
  description := "RUBI 4.3.10 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:12" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#12"

/-- RUBI 4.3.10 #13 -/
def rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting : CalculusRule where
  id := "integration.rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.app2 .mul (.app1 .cos (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.app2 .mul (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "n")))))]
  independent := ["c", "d", "m", "a", "b", "e", "f", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204944
  description := "RUBI 4.3.10 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:13" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#13"

/-- RUBI 4.3.10 #14 -/
def rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting : CalculusRule where
  id := "integration.rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1))))) (.app2 .mul (.int (-1)) (.var "n")))))]
  independent := ["c", "d", "m", "a", "b", "e", "f", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204945
  description := "RUBI 4.3.10 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:14" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#14"

/-- RUBI 4.3.10 #19 -/
def rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction : CalculusRule where
  id := "integration.rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 2) (.int 2))) (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.app1 .arctanh (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.var "a") (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.var "d")) (.pow (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.var "f")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .arctanh (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.var "a") (.int 2))) (.int (-1))))))]
  independent := ["c", "d", "a", "b", "e", "f"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 204951
  description := "RUBI 4.3.10 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:19" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#19"

/-- RUBI 4.3.10 #21 -/
def rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion : CalculusRule where
  id := "integration.rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "a") (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["c", "d", "a", "b", "e", "f"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)]
  priority := 204953
  description := "RUBI 4.3.10 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:21" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#21"

/-- RUBI 4.3.10 #24 -/
def rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated : CalculusRule where
  id := "integration.rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["c", "d", "m", "a", "b", "e", "f", "n"]
  priority := 204956
  description := "RUBI 4.3.10 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:24" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#24"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.10 #25 -/
def rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluated : CalculusRule where
  id := "integration.rubi04_03_10Rule027LinearPowerTimesPowerOfLinearInTanUnevaluated"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 204957
  description := "RUBI 4.3.10 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:25" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#25"

/-- RUBI 4.3.10 #26 -/
def rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluated : CalculusRule where
  id := "integration.rubi04_03_10Rule028LinearPowerTimesPowerOfLinearInCotUnevaluated"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))) (.var "n"))))]
  independent := ["u0", "u1", "m", "a", "b", "v0", "v1", "n"]
  conditions := [.ne (.var "u1") (.int 0),
    .ne (.var "v1") (.int 0)]
  priority := 204958
  description := "RUBI 4.3.10 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:26" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#26"

end

end OSR.Rubi
