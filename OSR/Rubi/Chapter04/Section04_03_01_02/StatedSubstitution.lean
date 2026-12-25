module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.3.1.2: substitution rules without the zeros of a radicand -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.1.2, source rule 4 (OSR legacy ID), with nonzero parameters -/
def rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:4"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.productExpression (.app1 .sec (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1
    .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-2)) (Toolkit.variableExpression "a")) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "f")) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.integerExpression 2) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "a")) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2))))
    (Toolkit.integerExpression (-1)))))]
  substs := [("osrIntegral1", (Toolkit.productExpression (.app1 .sec (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a")
    (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 103964
  description := "RUBI 4.3.1.2, source rule 4 (OSR legacy ID), with nonzero parameters"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:4"
    "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#4" "4.16.1"

/-- The heads `rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi04_03_01_02Rule004SecOverSqrtOfLinearInTanSubstitutionNondegenerate.heads : List HeadSemantics := []

end OSR.Rubi
