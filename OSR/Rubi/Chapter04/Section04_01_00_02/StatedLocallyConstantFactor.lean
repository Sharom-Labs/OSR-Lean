module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.2 #25 -/
def rubi04_01_00_02Rule027SqrtTanOverSecRewriting : CalculusRule where
  id := "integration.rubi04_01_00_02Rule027SqrtTanOverSecRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .root (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.pow (.app2 .root (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.app2 .root (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))]
  independent := ["b", "e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 13551
  description := "RUBI 4.1.0.2 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:25" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#25"

noncomputable def rubi04_01_00_02Rule027SqrtTanOverSecRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.0.2, Toolkit.Statements.Helpers.integrationRecovered_source rule 24 (OSR legacy ID). -/
def rubi04_01_00_02Rule026SecOverSqrtTanRewriting : CalculusRule where
  id := "integration.rubi04_01_00_02Rule026SecOverSqrtTanRewriting"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:24"
  x := "x"
  shape := .antiderivRec
  body := (Toolkit.productExpression (.app1 .sec (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression
    "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1
    .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f")
    (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.integerExpression 1) (Toolkit.powerExpression (Toolkit.productExpression (Toolkit.rootExpression (.app1 .cos (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))
    (Toolkit.integerExpression 2)) (Toolkit.rootExpression (.app1 .sin (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.integerExpression 2))) (Toolkit.integerExpression (-1)))))]
  independent := ["b", "e", "f"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  priority := 103157
  description := "RUBI 4.1.0.2, source rule 24 (OSR legacy ID)"
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:24"
    "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#24" "4.16.1"

noncomputable def rubi04_01_00_02Rule026SecOverSqrtTanRewriting.heads : List HeadSemantics := []

/-- RUBI 4.1.0.2 #26 -/
def rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting : CalculusRule where
  id := "integration.rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "m") (.var "n"))) (.int (-1)))))]
  independent := ["a", "e", "f", "m", "b", "n"]
  conditions := [.int (.app2 .add (.var "m") (.var "n")),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  priority := 203820
  description := "RUBI 4.1.0.2 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:26" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#26"

noncomputable def rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
