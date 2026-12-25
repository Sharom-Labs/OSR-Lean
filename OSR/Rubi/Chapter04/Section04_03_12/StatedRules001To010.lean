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

/-! # Rubi section 4.3.12: statements (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.3.12 #4 -/
def rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedForm : CalculusRule where
  id := "integration.rubi04_03_12Rule004LinearTimesCotOfQuadraticClosedForm"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:4"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .cot (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .sin (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 10603
  description := "RUBI 4.3.12 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:4" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#4"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedForm : CalculusRule where
  id := "integration.rubi04_03_12Rule003LinearTimesTanOfQuadraticClosedForm"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .tan (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .ln (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 4050
  description := "RUBI 4.3.12 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:3" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#3"

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

/-- integration.rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction -/
def rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction : CalculusRule where
  id := "integration.rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app1 .tan (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .ln (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 680
  description := "integration.rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:5" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#5"

end

section
open Calculus

/-- RUBI 4.3.12, Toolkit.Statements.Helpers.integrationRecovered_source rule 6 (OSR legacy ID). -/
def rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction : CalculusRule where
  id := "integration.rubi04_03_12Rule006LinearTimesCotOfQuadraticReduction"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:6"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.variableExpression "x"))) (.app1 .cot (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x"))) (Toolkit.productExpression
    (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2))))))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "e") (.app1 .ln (.app1 .sin (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x"))) (Toolkit.productExpression (Toolkit.variableExpression
    "c") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2))))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "c")) (Toolkit.integerExpression (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "c"))
    (Toolkit.variableExpression "d")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "e"))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "c")) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1")))
  integrals := [("osrIntegral1", (.app1 .cot (Toolkit.sumExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x"))) (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.powerExpression (Toolkit.variableExpression
    "x") (Toolkit.integerExpression 2))))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [(.ne (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "c")) (Toolkit.variableExpression "d")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "e"))) (Toolkit.integerExpression 0)),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 104233
  description := "RUBI 4.3.12, source rule 6 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:6"
    "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#6" "4.16.1"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.12 #1 -/
def rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi04_03_12Rule001PowerOfTanOfQuadraticUnevaluated"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .tan (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .tan (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))]
  independent := ["a", "b", "c", "n"]
  priority := 204980
  description := "RUBI 4.3.12 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:1" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#1"

/-- RUBI 4.3.12 #2 -/
def rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi04_03_12Rule002PowerOfCotOfQuadraticUnevaluated"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .cot (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app1 .cot (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))]
  independent := ["a", "b", "c", "n"]
  priority := 204981
  description := "RUBI 4.3.12 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:2" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#2"

/-- RUBI 4.3.12 #7 -/
def rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi04_03_12Rule009LinearPowerTimesPowerOfTanOfQuadraticUnevaluated"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n"]
  priority := 204986
  description := "RUBI 4.3.12 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:7" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#7"

/-- RUBI 4.3.12 #8 -/
def rubi04_03_12Rule010LinearPowerTimesPowerOfCotOfQuadraticUnevaluated : CalculusRule where
  id := "integration.rubi04_03_12Rule010LinearPowerTimesPowerOfCotOfQuadraticUnevaluated"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app1 .cot (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.var "n"))))]
  independent := ["d", "e", "m", "a", "b", "c", "n"]
  priority := 204987
  description := "RUBI 4.3.12 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n:8" "4 Trig functions/4.3 Tangent/4.3.12 (d+e x)^m tan(a+b x+c x^2)^n.m#8"

end

end OSR.Rubi
