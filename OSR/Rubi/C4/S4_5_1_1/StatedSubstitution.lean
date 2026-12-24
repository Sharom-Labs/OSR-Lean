module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.5.1.1: substitution rules without the zeros of a radicand -/

namespace OSR.Rubi.S4_5_1_1

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.1 #8, where the radicand is not zero -/
def rule9_nonzero_radicand : CRule where
  id := "integration.rubi_4_5_1_1_r8_nonzero_radicand"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:8"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  priority := 19608
  description := "RUBI 4.5.1.1 #8, where the radicand is not zero"
  provenance := Toolkit.Statements.Helpers.integrationRec196_migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:8" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#8"

/-- The heads `rule9_nonzero_radicand` uses, with their registered meanings. -/
noncomputable def rule9_nonzero_radicand.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_5_1_1
