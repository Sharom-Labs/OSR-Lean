module

public import OSR.HeadSemantics
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.3.7: a power of an integer power -/

namespace OSR.Rubi.S4_3_7

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.3.7 #15, off the branch cut of the new base -/
def rule2_offCut : CRule where
  id := "integration.rubi_4_3_7_r15_off_cut"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.var "n"))) (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1)))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "e", "f", "n", "p"]
  conditions := [.int (.var "n"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))]
  offCutComplex := [(.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1))))]
  priority := 204874
  description := "RUBI 4.3.7 #15, off the branch cut of the new base"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#15"

/-- The heads `rule2_offCut` uses, with their registered meanings. -/
noncomputable def rule2_offCut.heads : List OSR.HeadSem := []

/-- RUBI 4.3.7 #15, with absolute values -/
def rule2_real_form : CRule where
  id := "integration.rubi_4_3_7_r15_real_form"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n"))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1))))) (.app2 .mul (.var "n") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int (-1))))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["b", "e", "f", "n", "p"]
  conditions := [.int (.var "n"),
    .ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0)]
  priority := 204874
  description := "RUBI 4.3.7 #15, with absolute values"
  provenance := migratedList "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:15" "4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p.m#15"

/-- The heads `rule2_real_form` uses, with their registered meanings. -/
noncomputable def rule2_real_form.heads : List OSR.HeadSem := []

end OSR.Rubi.S4_3_7
