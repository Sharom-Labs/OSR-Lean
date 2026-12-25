module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.1.2: substitution rules without the zeros of a radicand -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.2, source rule 16 (OSR legacy ID), where the radicand is not zero -/
def rubi04_05_01_02Rule016SqrtOfLinearInCscTimesSqrtCscSubstitutionWhereRadicandNonzero : CalculusRule where
  id := "integration.rubi04_05_01_02Rule016SqrtOfLinearInCscTimesSqrtCscSubstitutionWhereRadicandNonzero"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:16"
  x := "x"
  shape := .antiderivSubst
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .csc (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression
    (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .csc (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-2)) (Toolkit.variableExpression "b")) (Toolkit.variableExpression "d")) (Toolkit.powerExpression (Toolkit.variableExpression "f") (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "b") (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression (-1)) (Toolkit.variableExpression "d")) (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression
    2)))) (Toolkit.integerExpression (-1)))))]
  substs := [("osrIntegral1", (Toolkit.productExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .cot (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.powerExpression (Toolkit.productExpression
    (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .csc (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression
    "d") (.app1 .csc (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "d", "e", "f"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 104271
  description := "RUBI 4.5.1.2, source rule 16 (OSR legacy ID), where the radicand is not zero"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:16"
    "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#16" "4.16.1"

/-- The heads `rubi04_05_01_02Rule016SqrtOfLinearInCscTimesSqrtCscSubstitutionWhereRadicandNonzero` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_02Rule016SqrtOfLinearInCscTimesSqrtCscSubstitutionWhereRadicandNonzero.heads : List HeadSemantics := []

end OSR.Rubi
