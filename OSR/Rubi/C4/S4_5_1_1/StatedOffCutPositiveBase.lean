module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.5.1.1: a power with a positive factor a, off the branch cuts -/

namespace OSR.Rubi.S4_5_1_1

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.1.1 #12, off the branch cuts of 1 + csc(c + d x) and 1 - csc(c + d x) -/
def rule13_offCut : CRule where
  id := "integration.rubi_4_5_1_1_r12_off_cut"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:12"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "n")) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .root (.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x")) (.pow (.var "a") (.int (-1))))) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "a") (.int 0),
    .ne (.var "d") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  priority := 204999
  description := "RUBI 4.5.1.1 #12, off the branch cuts of 1 + csc(c + d x) and 1 - csc(c + d x)"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:12" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#12"

/-- The heads `rule13_offCut` uses, with their registered meanings. -/
noncomputable def rule13_offCut.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_5_1_1
