module

public import OSR.Toolkit.AbsoluteRatios
public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.5.1.3: real forms with absolute values -/

namespace OSR.Rubi.S4_5_1_3

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.3 #5, with absolute values -/
def rule6_real_form : CRule where
  id := "integration.rubi_4_5_1_3_r5_real_form"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m"))) (.pow (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.int (-1)))))]
  conditions := []
  independent := ["g", "e", "f", "p", "a", "b", "m"]
  priority := 205098
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m:5" "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#5"
  description := "RUBI 4.5.1.3 #5, with absolute values"

/-- The heads `rule6_real_form` uses, with their registered meanings. -/
noncomputable def rule6_real_form.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_5_1_3
