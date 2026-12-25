module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.0.1: the square root of the absolute value of sin(2 e + 2 f x) -/

namespace OSR.Rubi.S4_1_0_1

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.0.1, source rule 11 (OSR legacy ID), with absolute values -/
def rule12_real_form : CRule where
  id := "integration.source_4_1_0_1_r11_real_form"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:11"
  shape := .antiderivRec; x := "x"
  body := (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_z 1) (Toolkit.Statements.Helpers.integrationRecovered_pow (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "a") (.app1 .sin (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2)) (Toolkit.Statements.Helpers.integrationRecovered_root (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "b") (.app1 .cos (Toolkit.Statements.Helpers.integrationRecovered_add (Toolkit.Statements.Helpers.integrationRecovered_v "e") (Toolkit.Statements.Helpers.integrationRecovered_mul (Toolkit.Statements.Helpers.integrationRecovered_v "f") (Toolkit.Statements.Helpers.integrationRecovered_v "x"))))) (Toolkit.Statements.Helpers.integrationRecovered_z 2))) (Toolkit.Statements.Helpers.integrationRecovered_z (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .root (.app1 .abs (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))))) (.int 2)) (.int (-1))))]
  conditions := []
  independent := ["a", "b", "e", "f"]
  priority := 103116
  provenance := Toolkit.Statements.Helpers.integrationRecovered_source "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:11"
    "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#11" "4.16.1"
  description := "RUBI 4.1.0.1, source rule 11 (OSR legacy ID), with absolute values"

/-- The heads `rule12_real_form` uses, with their registered meanings. -/
noncomputable def rule12_real_form.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_1_0_1
