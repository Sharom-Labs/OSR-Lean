module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.3.2.1: a split of the square root of c + d tan(e + f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.2.1, Toolkit.Statements.Helpers.integrationRecovered_source rule 41 (OSR legacy ID)., where c + d tan(e + f x) is not 0 -/
def rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero : CalculusRule where
  id := "integration.rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:41"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression
    (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)))
  result := (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.variableExpression "a") (Toolkit.variableExpression "c")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "d"))) (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression
    (-1)))) (Toolkit.variableExpression "osrIntegral1")) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "d") (Toolkit.powerExpression (Toolkit.variableExpression "a") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral2")))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))
    (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))), ("osrIntegral2", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e")
    (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "b") (Toolkit.productExpression (Toolkit.variableExpression "a") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x"))))))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "c") (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))
    (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0)]
  excluded := [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 104038
  description := "RUBI 4.3.2.1, source rule 41 (OSR legacy ID), where c + d tan(e + f x) is not 0"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:41"
    "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#41" "4.16.1"

/-- The heads `rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_03_02_01Rule044TwoSqrtsOfLinearInTanExpansionWhereRadicandNonzero.heads : List HeadSemantics := []

end OSR.Rubi
