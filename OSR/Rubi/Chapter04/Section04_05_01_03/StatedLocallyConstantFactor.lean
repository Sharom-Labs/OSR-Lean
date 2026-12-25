module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # Rubi section 4.5.1.3: a locally constant factor taken out (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.3 #5 -/
def rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting : CalculusRule where
  id := "integration.rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.int (-1)))))]
  independent := ["g", "e", "f", "p", "a", "b", "m"]
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 205098
  description := "RUBI 4.5.1.3 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:5" "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#5"

/-- The heads `rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting` uses, with their registered meanings. -/
noncomputable def rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.heads : List HeadSemantics := []

end

end OSR.Rubi
