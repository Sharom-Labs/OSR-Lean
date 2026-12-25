module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.2.2, Toolkit.Statements.Helpers.integrationRecovered_source rule 74 (OSR legacy ID). -/
def rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:74"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression
    (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1
    .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "d")
    (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression
    2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b")
    (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "d", "e", "f", "g"]
  conditions := [.defined (.app1 .ln (.var "d")),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 103448
  description := "RUBI 4.1.2.2, source rule 74 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:74"
    "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#74" "4.16.1"

noncomputable def rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.2.2, Toolkit.Statements.Helpers.integrationRecovered_source rule 75 (OSR legacy ID). -/
def rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:75"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression
    (Toolkit.productExpression (Toolkit.variableExpression "g") (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1
    .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "g")
    (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "d") (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression
    2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b")
    (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))))) (Toolkit.integerExpression (-1)))))]
  independent := ["a", "b", "d", "e", "f", "g"]
  conditions := [.defined (.app1 .ln (.var "g")),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 103450
  description := "RUBI 4.1.2.2, source rule 75 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:75"
    "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#75" "4.16.1"

noncomputable def rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.2.2 #21 -/
def rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting : CalculusRule where
  id := "integration.rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "m")]))) (.pow (.var "c") (.fn "k" (.args [(.var "m")])))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.app2 .mul (.pow (.var "g") (.app2 .mul (.int 2) (.fn "k" (.args [(.var "m")])))) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int 2) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 204056
  description := "RUBI 4.1.2.2 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:21" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#21"

/-- The heads `rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
