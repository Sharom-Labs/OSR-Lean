module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.1.3: real forms with absolute values -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.3 #5, with absolute values -/
def rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingRealForm : CalculusRule where
  id := "integration.rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingRealForm"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m"))) (.pow (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.int (-1)))))]
  conditions := []
  independent := ["g", "e", "f", "p", "a", "b", "m"]
  priority := 205098
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:5" "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#5"
  description := "RUBI 4.5.1.3 #5, with absolute values"

/-- The heads `rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingRealForm.heads : List HeadSemantics := []

end OSR.Rubi
