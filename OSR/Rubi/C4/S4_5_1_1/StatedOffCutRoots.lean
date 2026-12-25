module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.5.1.1: powers and roots of a new base, off the branch cuts -/

namespace OSR.Rubi.S4_5_1_1

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.1 #5, off a branch cut -/
def rule6_offCut : CRule where
  id := "integration.rubi_4_5_1_1_r5_off_cut"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")) (.int (-1)))))]
  independent := ["b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  offCutComplex := [(.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  priority := 204992
  description := "RUBI 4.5.1.1 #5, off a branch cut"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:5" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#5"

/-- The heads `rule6_offCut` uses, with their registered meanings. -/
noncomputable def rule6_offCut.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_5_1_1
