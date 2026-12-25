module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.0.1: the square root of the absolute value of sin(2 e + 2 f x) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.1, source rule 11 (OSR legacy ID), with absolute values -/
def rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm : CalculusRule where
  id := "integration.rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:11"
  shape := .antiderivRec; x := "x"
  body := (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "a") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .root (.app1 .abs (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))))) (.int 2)) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "e", "f"]
  priority := 103116
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:11"
    "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#11" "4.16.1"
  description := "RUBI 4.1.0.1, source rule 11 (OSR legacy ID), with absolute values"

/-- The heads `rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_01Rule012OneOverProductOfSqrtSinAndSqrtCosRewritingRealForm.heads : List HeadSemantics := []

end OSR.Rubi
