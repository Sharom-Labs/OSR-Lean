module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.1.1 #22 -/
def rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .root (.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)))]
  independent := ["a", "b", "c", "d"]
  conditions := [.defined (.app1 .ln (.app2 .add (.var "a") (.var "b"))),
    .ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  priority := 18044
  description := "RUBI 4.1.1.1 #22"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:22" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#22"

noncomputable def rubi04_01_01_01Rule025SqrtOfLinearInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.1.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 26 (OSR legacy ID). -/
def rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:26"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))))))
    (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))))))
    (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "b")) (Toolkit.integerExpression (-1)))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "c")
    (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "b")) (Toolkit.integerExpression (-1))))
    (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "b")) (Toolkit.integerExpression (-1)))) (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.variableExpression "x"))))))
    (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.defined (.app1 .ln (.app2 .add (.var "a") (.var "b"))),
    .ne (.app2 .add (.var "a") (.var "b")) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .mul (.var "a") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.var "b")) (.int (-1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  priority := 103205
  description := "RUBI 4.1.1.1, source rule 26 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:26"
    "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#26" "4.16.1"

noncomputable def rubi04_01_01_01Rule033OneOverSqrtOfLinearInSinRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
