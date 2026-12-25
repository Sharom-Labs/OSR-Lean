module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.1.0.2: real forms with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.2, source rule 24 (OSR legacy ID), with absolute values -/
def rubi04_01_00_02Rule026SecOverSqrtTanRewritingRealForm : CalculusRule where
  id := "integration.rubi04_01_00_02Rule026SecOverSqrtTanRewritingRealForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:24"
  shape := .antiderivRec; x := "x"
  body := (Toolkit.productExpression (.app1 .sec (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x")))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.variableExpression "b") (.app1 .tan (Toolkit.sumExpression (Toolkit.variableExpression "e") (Toolkit.productExpression (Toolkit.variableExpression "f") (Toolkit.variableExpression "x"))))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app1 .abs (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.app2 .root (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.pow (.app2 .root (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.int (-1))))]
  conditions := []
  independent := ["b", "e", "f"]
  priority := 103157
  provenance := Toolkit.provenanceFromRecoveredIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:24"
    "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#24" "4.16.1"
  description := "RUBI 4.1.0.2, source rule 24 (OSR legacy ID), with absolute values"

/-- The heads `rubi04_01_00_02Rule026SecOverSqrtTanRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_02Rule026SecOverSqrtTanRewritingRealForm.heads : List HeadSemantics := []

/-- RUBI 4.1.0.2 #25, with absolute values -/
def rubi04_01_00_02Rule027SqrtTanOverSecRewritingRealForm : CalculusRule where
  id := "integration.rubi04_01_00_02Rule027SqrtTanOverSecRewritingRealForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .root (.app1 .abs (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.app2 .root (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app1 .abs (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))))]
  conditions := [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)]
  independent := ["b", "e", "f"]
  priority := 13551
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:25" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#25"
  description := "RUBI 4.1.0.2 #25, with absolute values"

/-- The heads `rubi04_01_00_02Rule027SqrtTanOverSecRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_02Rule027SqrtTanOverSecRewritingRealForm.heads : List HeadSemantics := []

/-- RUBI 4.1.0.2 #26, with absolute values -/
def rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingRealForm : CalculusRule where
  id := "integration.rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingRealForm"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "a")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.var "n"))) (.pow (.app1 .abs (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")) (.pow (.pow (.app1 .abs (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.var "n"))) (.int (-1)))))]
  conditions := []
  independent := ["a", "e", "f", "m", "b", "n"]
  priority := 203820
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:26" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#26"
  description := "RUBI 4.1.0.2 #26, with absolute values"

/-- The heads `rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingRealForm.heads : List HeadSemantics := []

end OSR.Rubi
