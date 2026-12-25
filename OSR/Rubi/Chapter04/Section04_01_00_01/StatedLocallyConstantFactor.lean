module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 11 (OSR legacy ID). -/
def rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting : CalculusRule where
  id := "integration.rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:11"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "a") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2))
    (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "e")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "f")) (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2))
    (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "a") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "b")
    (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.rootExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression "e")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 2) (Toolkit.variableExpression
    "f")) (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))))]
  priority := 103116
  description := "RUBI 4.1.0.1, source rule 11 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:11"
    "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#11" "4.16.1"

noncomputable def rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
