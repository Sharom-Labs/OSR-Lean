module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.1.6: substitution rules without the zeros of a radicand -/

namespace OSR.Rubi.S4_1_6

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.6 #6, where the radicand is not zero -/
def rule6_nonzero_radicand : CRule where
  id := "integration.rubi_4_1_6_r6_nonzero_radicand"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.var "x")) (.int 2)) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0)]
  excluded := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  priority := 19682
  description := "RUBI 4.1.6 #6, where the radicand is not zero"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n:6" "4 Trig functions/4.1 Sine/4.1.6 (a+b cos+c sin)^n.m#6"

/-- The heads `rule6_nonzero_radicand` uses, with their registered meanings. -/
noncomputable def rule6_nonzero_radicand.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_1_6
