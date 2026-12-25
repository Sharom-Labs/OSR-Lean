module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.5.11: powers of e x and x, off the branch cut -/

namespace OSR.Rubi.S4_5_11

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.5.11 #13, off the branch cut of the power of x -/
def rule13_offCut : CRule where
  id := "integration.rubi_4_5_11_r13_off_cut"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  offCutComplex := [(.var "x")]
  priority := 205430
  description := "RUBI 4.5.11 #13, off the branch cut of the power of x"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:13" "4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p.m#13"

/-- The heads `rule13_offCut` uses, with their registered meanings. -/
noncomputable def rule13_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.5.11 #14, off the branch cut of the power of x -/
def rule14_offCut : CRule where
  id := "integration.rubi_4_5_11_r14_off_cut"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.fn "k" (.args [(.var "m")]))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")])))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "m")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  independent := ["e", "m", "a", "b", "c", "d", "n", "p"]
  conditions := [.int (.fn "k" (.args [(.var "m")]))]
  offCutComplex := [(.var "x")]
  priority := 205431
  description := "RUBI 4.5.11 #14, off the branch cut of the power of x"
  provenance := migrated "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:14" "4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p.m#14"

/-- The heads `rule14_offCut` uses, with their registered meanings. -/
noncomputable def rule14_offCut.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_5_11
