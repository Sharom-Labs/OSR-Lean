module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.3.1: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.3.1, source rule 40 (OSR legacy ID), off a branch cut -/
def rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):40"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "A") (Toolkit.productExpression (Toolkit.variableExpression "B") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression
    (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "d")
    (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "d")
    (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.sumExpression (Toolkit.variableExpression "A") (Toolkit.productExpression (Toolkit.variableExpression "B") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression
    "x")))))) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression
    (Toolkit.variableExpression "b") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  independent := ["A", "B", "a", "b", "d", "e", "f"]
  conditions := [.ne (.var "f") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 103547
  description := "RUBI 4.1.3.1, source rule 40 (OSR legacy ID), off a branch cut"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):40"
    "4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin).m#40" "4.16.1"

/-- The heads `rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

end OSR.Rubi
